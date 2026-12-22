---------------------------- MODULE ServerBeat ------------------------------
(***************************************************************************)
(* The server heartbeat beside the per-pool heartbeats (the user's        *)
(* decisions of 2026-12-12, after review 7; docs/research/                *)
(* enclosure-heartbeat.md).                                                *)
(*                                                                         *)
(* O serves one pool made of Vdevs (each survives F lost members); T is    *)
(* the other head. The enclosure E holds the pool's members and other     *)
(* drives. Each head has one block per drive. O's pool beat lands its     *)
(* block on the set drives S each round; each head's server beat lands its *)
(* block on one drive per round, in turn over E (Ord), so a rotation is    *)
(* P = Len(Ord) rounds. O's block carries its newest-data list W and the  *)
(* round it was sent; T's block carries the version of the list it holds  *)
(* from O (its acknowledgement).                                           *)
(*                                                                         *)
(* Present and absent (Land + Read > N): a head is present while its      *)
(* block landed on at least Land drives in the last 2P rounds; it reads   *)
(* its peer absent when at least Read drives showed the peer's block      *)
(* unchanged for 2P rounds of reads in a row.                             *)
(*                                                                         *)
(* With no network answering:                                              *)
(* - O is alive while: it is present and reads T absent (the exemption,   *)
(*   replacing planned downtime); or its pool beat lands on a set drive  *)
(*   of every list T may hold (Rule) and it is present or T has          *)
(*   acknowledged one of its lists (oAcked).                              *)
(* - T, only while present, takes fast by route (a) (a list received     *)
(*   from O, every set drive of it read unchanged for H rounds, no sign  *)
(*   of O anywhere) or by the slow path (a list not received from O, O   *)
(*   read absent for H rounds). By route (a) it must reach every drive    *)
(*   of the list (the newest-data rule); by the slow path, every member:  *)
(*   with no list from O, its list is unknown, not its own old one.       *)
(* - T, started, reads a rotation before it writes its first block, so   *)
(*   that block acknowledges O's current list (ReadFirst).                *)
(*                                                                         *)
(* Mutants: NoPresence (T takes while not present); SlowAny (the slow     *)
(* path with a list received from O); SlowOwnList (the slow path's        *)
(* newest-data rule on T's own old list); KeepUnacked (O, not present, keeps *)
(* a pool T never acknowledged a list for: the rule since the user's      *)
(* decision of 2026-12-13, TRUE in every configuration but those that     *)
(* check the old cut-off rule); ExemptAlone (O exempt without             *)
(* being present); Read too small (Land + Read <= N); ReadFirst = FALSE;  *)
(* NoFreshMajority (T takes without reading Read drives at the take: the   *)
(* fifteenth review's V1). Broadcast (the user's decision, 2026-12-13): a  *)
(* changed list is written at once on every drive O reaches, a floor once *)
(* on Land; TRUE in every configuration.                                  *)
(*                                                                         *)
(* NoTwoServing: T never takes while O still serves.                       *)
(* NoLostWrite: what T imports holds every write O acknowledged (fails    *)
(* only by section 7's rejoin gap, so not checked with Rejoin).           *)
(***************************************************************************)
EXTENDS Naturals, FiniteSets, Sequences

CONSTANTS Members, Vdevs, S, F, E, Ord, Win, Land, Read, L, H, MaxVer, MaxTick,
          MaxFaults, TDown, TFromO, TW0, Rejoin, NetStart, OStart, TStart,
          NoPresence, SlowAny, SlowOwnList, KeepUnacked, ExemptAlone, ReadFirst,
          OneLoss, CrashT, RestartO, Broadcast, NoFreshMajority, BroadcastRetry

ASSUME S \subseteq Members /\ UNION Vdevs = Members /\ Members \subseteq E
ASSUME {Ord[i] : i \in 1..Len(Ord)} = E /\ Len(Ord) = Cardinality(E)
ASSUME H > L /\ Win >= 1 /\ TW0 \subseteq Members
ASSUME OStart \subseteq E /\ TStart \subseteq E

P == Len(Ord)
(* The window: two rotations (Win = 2 * P) in the design, for timing; the  *)
(* argument holds for any window both counts share, so checks may shorten  *)
(* it to shrink the state space.                                           *)
W2 == Win
Min(a, b) == IF a < b THEN a ELSE b
Max(X) == CHOOSE m \in X : \A n \in X : n <= m

VARIABLES
  ver, top,         \* newest write per member; newest acknowledged
  opath, tpath,     \* drives O, T reach
  dead,             \* drives that died
  fenced,           \* members T preempted when it took the pool
  net,              \* a network between O and T answers
  oblk,             \* [E -> [c, w]]: O's block on each drive
  tblk,             \* [E -> [c, a]]: T's block on each drive
  pubs,             \* [c, w] lists O sent that T may hold
  oUp, serving, na, \* O running; O serving; rounds O has not been alive
  oAcked,           \* O has seen T acknowledge one of its lists
  olw, tlw,         \* [E -> 0..W2]: rounds since each head's block last landed there
  ou, tu,           \* [E -> 0..W2]: rounds in a row each read the peer's block unchanged
  obase, tbase,     \* [E -> Nat]: the peer's counter each last read there
  opos, tpos,       \* server-beat rotation positions
  tUp, tRead,       \* T running; rounds T has read since it started
  sil, sAbs,        \* T's fast count (route (a)) and slow count (O absent)
  tW, tWc, tFromO,  \* the list T holds, its round, and whether it came from O
  tAckL,            \* the acknowledgement T's last landed block carried
  took, got, tick, faults, regained,
  exUsed,           \* ghost: O once served a round on the exemption alone
  tsg, osg          \* [0..W2]: rounds since each head last saw a change of its peer's block anywhere

vars == <<ver, top, opath, tpath, dead, fenced, net, oblk, tblk, pubs, oUp, serving, na,
          oAcked, olw, tlw, ou, tu, obase, tbase, opos, tpos, tUp, tRead, sil, sAbs,
          tW, tWc, tFromO, tAckL, took, got, tick, faults, regained, exUsed, tsg, osg>>

Cur == {d \in Members : ver[d] = top}

W0 == IF TFromO THEN TW0 ELSE Members

Init ==
  /\ ver = [d \in Members |-> 0] /\ top = 0
  /\ opath = OStart /\ tpath = TStart /\ dead = {} /\ fenced = {}
  /\ net = NetStart
  (* O's list to start: TW0 where T received it from O, else every member. *)
  /\ oblk = [d \in E |-> [c |-> 0, w |-> W0]]
  /\ tblk = [d \in E |-> [c |-> 0, a |-> 0]]
  /\ pubs = {[c |-> 0, w |-> W0]}
  /\ oUp = TRUE /\ serving = TRUE /\ na = 0
  /\ oAcked = TFromO
  (* Both heads have run a while: present where they reach, baselines set. *)
  /\ olw = [d \in E |-> IF d \in OStart THEN 0 ELSE W2]
  /\ tlw = [d \in E |-> IF d \in TStart /\ ~TDown THEN 0 ELSE W2]
  /\ ou = [d \in E |-> 0] /\ tu = [d \in E |-> 0]
  /\ obase = [d \in E |-> 0] /\ tbase = [d \in E |-> 0]
  /\ opos \in 0..(P - 1) /\ tpos \in 0..(P - 1)
  /\ tUp = ~TDown /\ tRead = IF TDown THEN 0 ELSE P
  /\ sil = 0 /\ sAbs = 0
  /\ tW = TW0 /\ tWc = 0 /\ tFromO = TFromO /\ tAckL = 0
  /\ took = FALSE /\ got = 0
  /\ tick = 0 /\ faults = 0 /\ regained = FALSE /\ exUsed = FALSE
  /\ tsg = 0 /\ osg = 0

OW == ((opath \ dead) \ fenced) \cap Members   \* the members O's writes reach
(* ZFS runs the pool on X while every vdev keeps all but F members.        *)
Runs(X) == \A v \in Vdevs : Cardinality(v \cap X) >= Cardinality(v) - F

Present(lw) == Cardinality({d \in E : lw[d] < W2}) >= Land
Absent(u) == Cardinality({d \in E : u[d] >= W2}) >= Read
(* The user's decision, 2026-12-13: absent also needs no change seen on   *)
(* any drive the reader reads, for W2 rounds: tsg and osg remember the     *)
(* last change seen anywhere, whatever drive it was on and whether that  *)
(* drive still reads (review 15, V10).                                    *)
AbsentNoSign(u, R) == Absent(u) /\ \A d \in R : u[d] >= W2   \* superseded by tsg, osg (V10)
TPresNow == Present(tlw)

(* O writes and acknowledges a write that ZFS can commit.                  *)
Write ==
  /\ oUp /\ serving /\ top < MaxVer /\ Runs(OW)
  /\ top' = top + 1
  /\ ver' = [d \in Members |-> IF d \in OW THEN top + 1 ELSE ver[d]]
  /\ UNCHANGED <<opath, tpath, dead, fenced, net, oblk, tblk, pubs, oUp, serving, na,
                 oAcked, olw, tlw, ou, tu, obase, tbase, opos, tpos, tUp, tRead, sil, sAbs,
                 tW, tWc, tFromO, tAckL, took, got, tick, faults, regained, exUsed, tsg, osg>>

NetOK == net /\ tUp
(* One round: both heads land, then both read.                             *)
PoolLanded == IF oUp /\ serving THEN (S \cap opath) \ (dead \cup fenced) ELSE {}
OSrv == Ord[opos + 1]
TSrv == Ord[tpos + 1]
(* O's server beat: while its agent runs; not on drives T now holds.      *)
OSrvLanded == IF oUp /\ OSrv \in (opath \ dead) \ fenced THEN {OSrv} ELSE {}
OLanded == PoolLanded \cup OSrvLanded
(* T's server beat: once it has read a rotation (ReadFirst). When the     *)
(* acknowledgement it carries changed, T also writes its block at once on *)
(* a set drive it reaches (the first in Ord), as today's slot does.        *)
Sent == [c |-> tick + 1, w |-> Cur]
TAck == IF tFromO THEN tWc ELSE 0
FirstIn(X) == Ord[CHOOSE i \in 1..P : Ord[i] \in X /\ \A j \in 1..P : Ord[j] \in X => i <= j]
TReady == tUp /\ (tRead >= P \/ ~ReadFirst)
TAckSet == (S \cap tpath) \ dead
TLanded == (IF TReady /\ TSrv \in tpath \ dead THEN {TSrv} ELSE {})
           \cup (IF TReady /\ TAck > tAckL /\ TAckSet # {} THEN {FirstIn(TAckSet)} ELSE {})

(* Broadcast (the user's decision, 2026-12-13): when O's list changes, O  *)
(* writes its block at once on every drive it reaches; on at least Land    *)
(* (half the enclosure) the new list is a floor and the older ones no      *)
(* longer bind O. T meets it only by a fresh majority read (V1).           *)
LastW == (CHOOSE e \in pubs : \A f \in pubs : f.c <= e.c).w
(* BroadcastRetry (2026-12-14; protocol 10.8, "retries"): while an older  *)
(* list still binds O (no floor yet on the current one), O broadcasts     *)
(* again each round; FALSE in the earlier configurations (one attempt).   *)
(* Review 17, C16: a retry goes on until the current list is read back  *)
(* on Land drives; a landing on fewer is sent, not published.            *)
OnLand(w) == Cardinality({d \in E : oblk[d].w = w}) >= Land
BC == IF Broadcast /\ oUp /\ (Cur # LastW \/ (BroadcastRetry /\ ~OnLand(Cur)))
        THEN (opath \ dead) \ fenced ELSE {}
OLandedB == OLanded \cup BC

Tick ==
  /\ tick < MaxTick
  /\ tick' = tick + 1
  /\ opos' = (opos + 1) % P /\ tpos' = (tpos + 1) % P
  /\ oblk' = [d \in E |-> IF d \in OLandedB THEN [c |-> tick + 1, w |-> Cur] ELSE oblk[d]]
  /\ tblk' = [d \in E |-> IF d \in TLanded THEN [c |-> tick + 1, a |-> TAck] ELSE tblk[d]]
  /\ olw' = [d \in E |-> IF d \in OLandedB THEN 0 ELSE Min(olw[d] + 1, W2)]
  /\ tlw' = [d \in E |-> IF d \in TLanded THEN 0 ELSE Min(tlw[d] + 1, W2)]
  /\ tAckL' = IF TLanded # {} THEN TAck ELSE tAckL
  (* O reads T's blocks on the drives it reaches.                          *)
  /\ LET OR == IF oUp THEN opath \ dead ELSE {}
         ou1 == [d \in E |-> IF d \notin OR THEN 0
                             ELSE IF tblk'[d].c # obase[d] THEN 0
                             ELSE Min(ou[d] + 1, W2)]
         ack == Max({tblk'[d].a : d \in OR} \cup {0})
         seenAck == \E d \in OR : tblk'[d].c # 0 /\ tblk'[d].a > 0
         acked == oAcked \/ NetOK \/ seenAck
         pubsNow == {e \in pubs : e.c >= ack} \cup (IF OLandedB # {} THEN {Sent} ELSE {})
         pubsF == IF NetOK \/ Cardinality(BC) >= Land THEN {Sent} ELSE pubsNow
         rule == \A e \in pubsF : e.w \cap S \cap OLandedB # {}
         opres == Present(olw')
         osign == \E d \in OR : tblk'[d].c # obase[d]
         osg1 == IF osign THEN 0 ELSE Min(osg + 1, W2)
         exempt == Absent(ou1) /\ osg1 >= W2 /\ (opres \/ ExemptAlone)
         alive == \/ NetOK
                  \/ exempt
                  \/ rule /\ (opres \/ acked \/ KeepUnacked)
     IN /\ ou' = ou1
        /\ obase' = [d \in E |-> IF d \in OR THEN tblk'[d].c ELSE obase[d]]
        /\ oAcked' = acked
        /\ pubs' = pubsF
        /\ osg' = osg1
        /\ na' = IF ~(oUp /\ serving) \/ alive THEN 0 ELSE na + 1
        /\ serving' = (serving /\ oUp /\ (alive \/ na + 1 < L))
        /\ exUsed' = (exUsed \/ (oUp /\ serving /\ exempt /\ ~rule /\ ~NetOK))
  (* T reads O's blocks on the drives it reaches.                          *)
  /\ LET TR == IF tUp THEN tpath \ dead ELSE {}
         tu1 == [d \in E |-> IF d \notin TR THEN 0
                             ELSE IF oblk'[d].c # tbase[d] THEN 0
                             ELSE Min(tu[d] + 1, W2)]
         sign == \E d \in TR : oblk'[d].c # tbase[d]
         newest == {d \in TR : \A e \in TR : oblk'[d].c >= oblk'[e].c}
         nb == CHOOSE d \in newest : TRUE
         tpres == Present(tlw') \/ NoPresence
         cov == tW \cap S # {} /\ tW \cap S \subseteq TR
         tsg1 == IF sign THEN 0 ELSE Min(tsg + 1, W2)
     IN IF ~tUp \/ took THEN UNCHANGED <<tu, tbase, tRead, sil, sAbs, tW, tWc, tFromO, tsg>>
        ELSE /\ tu' = tu1
             /\ tsg' = tsg1
             /\ tbase' = [d \in E |-> IF d \in TR THEN oblk'[d].c ELSE tbase[d]]
             /\ tRead' = Min(tRead + 1, P)
             /\ IF net /\ oUp
                  THEN /\ sil' = 0 /\ sAbs' = 0
                       /\ tW' = Cur /\ tWc' = tick + 1 /\ tFromO' = TRUE
                  ELSE /\ IF TR # {} /\ oblk'[nb].c > tWc
                            THEN tW' = oblk'[nb].w /\ tWc' = oblk'[nb].c /\ tFromO' = TRUE
                            ELSE UNCHANGED <<tW, tWc, tFromO>>
                       /\ sil' = IF ~sign /\ tpres /\ cov THEN sil + 1 ELSE 0
                       /\ sAbs' = IF Absent(tu1) /\ tsg1 >= W2 /\ tpres THEN sAbs + 1 ELSE 0
  /\ UNCHANGED <<ver, top, opath, tpath, dead, fenced, net, oUp, tUp, took, got,
                 faults, regained>>

(* ZFS on T imports the newest write it can read on enough members.        *)
Readable(X) == {v \in {ver[d] : d \in X} : Runs({d \in X : ver[d] >= v})}
Imports(X) == IF Readable(X) = {} THEN 0 ELSE CHOOSE v \in Readable(X) : \A w \in Readable(X) : w <= v
TReach == (tpath \ dead) \cap Members
TakeOver ==
  /\ tUp /\ ~took /\ (TPresNow \/ NoPresence)
  (* The claim's sweep reads a strict majority now (review 15, V1).       *)
  /\ NoFreshMajority \/ Cardinality(tpath \ dead) >= Read
  (* Route (a), and the newest-data rule on the list received from O.    *)
  (* The slow path, with no list from O: what O wrote since is unknown, so *)
  (* the list is every member, and ZFS finds the newest write (mutant      *)
  (* SlowOwnList: T's own old list instead).                               *)
  /\ \/ tFromO /\ sil >= H /\ tW \subseteq TReach
     \/ /\ ~tFromO \/ SlowAny
        /\ sAbs >= H
        (* SlowAny keeps the every-member test, so that it changes only the  *)
        (* route decision (sixteenth review, B9; 2026-12-14).                *)
        /\ IF SlowOwnList THEN tW \subseteq TReach ELSE Members \subseteq TReach
  /\ Readable(TReach) # {}
  /\ took' = TRUE /\ got' = Imports(TReach) /\ fenced' = TReach
  /\ UNCHANGED <<ver, top, opath, tpath, dead, net, oblk, tblk, pubs, oUp, serving, na,
                 oAcked, olw, tlw, ou, tu, obase, tbase, opos, tpos, tUp, tRead, sil, sAbs,
                 tW, tWc, tFromO, tAckL, tick, faults, regained, exUsed, tsg, osg>>

(* T starts (down from the start, or after CrashT): it keeps the list on   *)
(* its boot disk; its first read sets the baselines, showing no change.    *)
TBoot ==
  /\ ~tUp /\ ~took /\ tUp' = TRUE /\ tRead' = 0 /\ sil' = 0 /\ sAbs' = 0 /\ tsg' = 0
  /\ tbase' = [d \in E |-> IF d \in tpath \ dead THEN oblk[d].c ELSE tbase[d]]
  /\ tu' = [d \in E |-> 0]
  /\ UNCHANGED <<ver, top, opath, tpath, dead, fenced, net, oblk, tblk, pubs, oUp, serving, na,
                 oAcked, olw, tlw, ou, obase, opos, tpos, tW, tWc, tFromO, tAckL, took, got, tick,
                 faults, regained, exUsed, osg>>

(* Faults.                                                                 *)
Fault == faults < MaxFaults /\ faults' = faults + 1
NetDown == net /\ Fault /\ net' = FALSE
  /\ UNCHANGED <<ver, top, opath, tpath, dead, fenced, oblk, tblk, pubs, oUp, serving, na,
                 oAcked, olw, tlw, ou, tu, obase, tbase, opos, tpos, tUp, tRead, sil, sAbs,
                 tW, tWc, tFromO, tAckL, took, got, tick, regained, exUsed, tsg, osg>>
Crash == oUp /\ Fault /\ oUp' = FALSE
  /\ UNCHANGED <<ver, top, opath, tpath, dead, fenced, net, oblk, tblk, pubs, serving, na,
                 oAcked, olw, tlw, ou, tu, obase, tbase, opos, tpos, tUp, tRead, sil, sAbs,
                 tW, tWc, tFromO, tAckL, took, got, tick, regained, exUsed, tsg, osg>>
(* T's host dies; it may start again (TBoot).                              *)
TCrash == CrashT /\ tUp /\ ~took /\ Fault /\ tUp' = FALSE
  /\ tlw' = [d \in E |-> W2]
  /\ UNCHANGED <<ver, top, opath, tpath, dead, fenced, net, oblk, tblk, pubs, oUp, serving, na,
                 oAcked, olw, ou, tu, obase, tbase, opos, tpos, tRead, sil, sAbs,
                 tW, tWc, tFromO, tAckL, took, got, tick, regained, exUsed, tsg, osg>>
(* O's agent restarts; the pool goes on serving. It forgets its reading    *)
(* and its landings (memory), not its lists or acknowledgements (disk).   *)
ORestart == RestartO /\ oUp /\ Fault
  /\ ou' = [d \in E |-> 0] /\ olw' = [d \in E |-> W2] /\ osg' = 0
  /\ obase' = [d \in E |-> tblk[d].c]
  /\ UNCHANGED <<ver, top, opath, tpath, dead, fenced, net, oblk, tblk, pubs, oUp, serving, na,
                 oAcked, tlw, tu, tbase, opos, tpos, tUp, tRead, sil, sAbs,
                 tW, tWc, tFromO, tAckL, took, got, tick, regained, exUsed, tsg>>
Die(d) == d \notin dead /\ Fault /\ dead' = dead \cup {d}
  /\ UNCHANGED <<ver, top, opath, tpath, fenced, net, oblk, tblk, pubs, oUp, serving, na,
                 oAcked, olw, tlw, ou, tu, obase, tbase, opos, tpos, tUp, tRead, sil, sAbs,
                 tW, tWc, tFromO, tAckL, took, got, tick, regained, exUsed, tsg, osg>>
OLose(d) == d \in opath /\ (~OneLoss \/ opath = OStart) /\ Fault /\ opath' = opath \ {d}
  /\ UNCHANGED <<ver, top, tpath, dead, fenced, net, oblk, tblk, pubs, oUp, serving, na,
                 oAcked, olw, tlw, ou, tu, obase, tbase, opos, tpos, tUp, tRead, sil, sAbs,
                 tW, tWc, tFromO, tAckL, took, got, tick, regained, exUsed, tsg, osg>>
TLose(d) == d \in tpath /\ ~took /\ Fault /\ tpath' = tpath \ {d}
  /\ UNCHANGED <<ver, top, opath, dead, fenced, net, oblk, tblk, pubs, oUp, serving, na,
                 oAcked, olw, tlw, ou, tu, obase, tbase, opos, tpos, tUp, tRead, sil, sAbs,
                 tW, tWc, tFromO, tAckL, took, got, tick, regained, exUsed, tsg, osg>>
(* O reaches a drive again; a pool member is resilvered and written.      *)
ORegain(d) ==
  /\ Rejoin /\ oUp /\ d \notin opath /\ d \notin dead
  /\ opath' = opath \cup {d}
  /\ IF d \in Members /\ serving
       THEN ver' = [ver EXCEPT ![d] = top] /\ regained' = TRUE
       ELSE UNCHANGED <<ver, regained>>
  /\ UNCHANGED <<top, tpath, dead, fenced, net, oblk, tblk, pubs, oUp, serving, na,
                 oAcked, olw, tlw, ou, tu, obase, tbase, opos, tpos, tUp, tRead, sil, sAbs,
                 tW, tWc, tFromO, tAckL, took, got, tick, faults, exUsed, tsg, osg>>

Next ==
  \/ Write \/ Tick \/ TakeOver \/ TBoot \/ NetDown \/ Crash \/ TCrash \/ ORestart
  \/ \E d \in E : Die(d) \/ OLose(d) \/ TLose(d) \/ ORegain(d)

Spec == Init /\ [][Next]_vars

NoTwoServing == took => ~(oUp /\ serving)
NoLostWrite == took => got = top
(* Witnesses, each expected to be violated (a state showing it reached):  *)
(* the exemption kept the pool served where the pool rule would not;    *)
(* then T came back and is present, and O still serves, no longer       *)
(* exempt. Mutant ReadFirst = FALSE must not reach the second.           *)
NoExemptUse == ~exUsed
NoServeAfterReturn ==
  ~(exUsed /\ tUp /\ tRead >= P /\ Present(tlw) /\ oUp /\ serving
    /\ ~(Absent(ou) /\ osg >= W2) /\ ~took)
(* The lemma the design rests on: a present head is never read absent.     *)
(* Checked with plain Absent, stronger than the rule's absence (which also *)
(* needs no change seen for W2 rounds).                                    *)
(* T stops reading once it has taken the pool (the model's simplification: *)
(* its counts then stand still), so its half applies to T as a reader.    *)
PresentNotAbsent ==
  /\ (oUp /\ Present(olw)) => ~(tUp /\ ~took /\ Absent(tu))
  /\ (tUp /\ Present(tlw)) => ~(oUp /\ Absent(ou))
=============================================================================
