------------------------------ MODULE LiveW --------------------------------
(***************************************************************************)
(* Liveness by the drives (shared-storage 10.5, 10.7, 11.2; the user's    *)
(* decisions of 2026-12-12, after review 5).                               *)
(*                                                                         *)
(* O serves one pool, made of Vdevs (each survives F lost members). Its    *)
(* disk heartbeat goes to the set S, chosen as whole vdevs. Each round O   *)
(* lands its block on the set drives it reaches, with its newest-data     *)
(* list W and the round number in it. T, the other head, reads O's block *)
(* on the set drives it reaches; a block that changed is a sign of life,  *)
(* and brings O's W if newer than the one T holds.                          *)
(*                                                                         *)
(* Acknowledgements (10.7): T acknowledges the round of the list it holds *)
(* on every path: a network (instant), or its own slot on a set drive     *)
(* (a guest key, 13.2). O reads acknowledgements on the drives it reaches. *)
(* O's obligations (pubs) are the lists it sent from the last round T     *)
(* acknowledged on.                                                        *)
(*                                                                         *)
(* The rule (Alive = "rule"): with no network answer, O is alive in a     *)
(* round when its block landed on a set drive of every list in pubs and   *)
(* on at least SrvT set drives. T takes after H silent rounds, reaching    *)
(* every drive of the list it holds (the newest-data rule), and only on    *)
(* rounds where it covered the pool by route (a), every set drive of its *)
(* list read, or route (b), at least TakeT set drives read. SrvT + TakeT  *)
(* exceed the set: any TakeT drives include one O lands on.               *)
(*                                                                         *)
(* Planned downtime (Planned): T left on purpose, promising to take       *)
(* nothing on silence until O confirms it back. O holds the promise and   *)
(* is alive whatever its landings. Back, T announces itself on a drive;   *)
(* O confirms only in a round where it meets the rule, and applies the    *)
(* rule from that round on; T is released only by reading the            *)
(* confirmation. Mutant EarlyRelease: T released by any sign of O.         *)
(* O records the promise on its boot disk (pdisk); its agent may restart  *)
(* (ORestart), taking the exemption back from that record. O retires the *)
(* record before it sends the confirmation (10.8; review 6, M3). Mutant   *)
(* NoRetire: it retires only after sending, so a restart between the two *)
(* gives back an exemption T was already released from.                  *)
(*                                                                         *)
(* NoTwoServing: T never takes while O still serves.                       *)
(* NoLostWrite: what T imports holds every write O acknowledged (fails    *)
(* only by section 7's rejoin gap).                                        *)
(* DeathsDontStop: with drives dying and no path lost or regained, O      *)
(* keeps serving while ZFS can run the pool.                              *)
(*                                                                         *)
(* Mutants: Alive = "pubs" (no threshold), "current" (a drive of O's      *)
(* newest W only), "any" (any set drive); Take = "loose" (T reaches Need  *)
(* drives of its W); thresholds that do not exceed the set.               *)
(***************************************************************************)
EXTENDS Naturals, FiniteSets

CONSTANTS Members, Vdevs, S, F, SrvT, TakeT, Alive, Take, L, H, MaxVer, MaxTick,
          MaxFaults, TDown, Rejoin, Planned, EarlyRelease, DiskAck,
          OStart, TStart, NetStart, NoRetire

ASSUME S \subseteq Members /\ UNION Vdevs = Members
ASSUME Alive \in {"rule", "pubs", "current", "any"}
ASSUME Take \in {"strict", "loose"} /\ H > L
ASSUME Planned => TDown
ASSUME OStart \subseteq Members /\ TStart \subseteq Members

N == Cardinality(Members)
Need == N - F * Cardinality(Vdevs)
Max(X) == CHOOSE m \in X : \A n \in X : n <= m

VARIABLES
  ver, top,        \* newest write per member; newest acknowledged
  opath, tpath,    \* members O, T reach
  dead,            \* members that died
  fenced,          \* members T preempted when it took the pool
  net,             \* a network between O and T answers
  blk,             \* [Members -> [c, w, conf]]: O's last block landed there
  pubs,            \* [c, w] lists O sent that T may hold
  ackd,            \* [Members -> round]: T's acknowledgement slot on the drive
  oUp, serving, na,\* O running; O serving; rounds O has not been alive
  tUp, base, sil, tW, tWc,  \* T: baselines, silent rounds, the W it holds and its round
  promise,         \* O is exempt by T's promise (planned downtime), as its agent holds it
  pdisk,           \* O's boot disk still records the promise unretired
  backd,           \* drives on which T announced its return
  bound,           \* T bound by its promise
  took, got,       \* T imported the pool, and the newest write it got
  tick, faults, regained

vars == <<ver, top, opath, tpath, dead, fenced, net, blk, pubs, ackd, oUp, serving, na,
          tUp, base, sil, tW, tWc, promise, pdisk, backd, bound, took, got, tick, faults, regained>>

Cur == {d \in Members : ver[d] = top}

Init ==
  /\ ver = [d \in Members |-> 0] /\ top = 0
  /\ opath = OStart /\ tpath = TStart /\ dead = {} /\ fenced = {}
  /\ net = NetStart
  /\ blk = [d \in Members |-> [c |-> 0, w |-> Members, conf |-> ~Planned]]
  /\ pubs = {[c |-> 0, w |-> Members]}
  /\ ackd = [d \in Members |-> 0]
  /\ oUp = TRUE /\ serving = TRUE /\ na = 0
  /\ tUp = ~TDown /\ base = [d \in Members |-> 0] /\ sil = 0
  /\ tW = Members /\ tWc = 0
  /\ promise = Planned /\ pdisk = Planned /\ backd = {} /\ bound = Planned
  /\ took = FALSE /\ got = 0
  /\ tick = 0 /\ faults = 0 /\ regained = FALSE

OW == (opath \ dead) \ fenced      \* the members O's writes reach
(* ZFS runs the pool on X while every vdev keeps all but F members.        *)
Runs(X) == \A v \in Vdevs : Cardinality(v \cap X) >= Cardinality(v) - F

(* O writes and acknowledges a write that ZFS can commit.                  *)
Write ==
  /\ oUp /\ serving /\ top < MaxVer /\ Runs(OW)
  /\ top' = top + 1
  /\ ver' = [d \in Members |-> IF d \in OW THEN top + 1 ELSE ver[d]]
  /\ UNCHANGED <<opath, tpath, dead, fenced, net, blk, pubs, ackd, oUp, serving, na,
                 tUp, base, sil, tW, tWc, promise, pdisk, backd, bound, took, got, tick, faults, regained>>

(* One round: O lands its block, judges itself; then T reads.              *)
Landed == IF oUp /\ serving THEN (S \cap opath) \ (dead \cup fenced) ELSE {}
(* A network answers only while T runs.                                   *)
NetOK == net /\ tUp
(* The newest round T acknowledged that O can read: on a network, or in   *)
(* T's slot on a set drive O reaches.                                      *)
AckSeen == Max({ackd[d] : d \in (S \cap opath) \ dead} \cup {0})
Sent == [c |-> tick + 1, w |-> Cur]
PubsNow == {e \in pubs : e.c >= AckSeen} \cup (IF Landed # {} THEN {Sent} ELSE {})
Rule ==
  CASE Alive = "rule"    -> /\ \A e \in PubsNow : e.w \cap S \cap Landed # {}
                            /\ Cardinality(Landed) >= SrvT
    [] Alive = "pubs"    -> \A e \in PubsNow : e.w \cap S \cap Landed # {}
    [] Alive = "current" -> Cur \cap S \cap Landed # {}
    [] Alive = "any"     -> Landed # {}
AliveNow == NetOK \/ promise \/ Rule
(* O confirms T back, ending the promise, in a round where it meets the   *)
(* rule, once it hears T (a network, or T's announcement on a drive).     *)
Confirm == promise /\ Rule /\ (NetOK \/ backd \cap (opath \ dead) # {})
Newer(d, e) == blk'[d].c >= blk'[e].c
Tick ==
  /\ tick < MaxTick
  /\ tick' = tick + 1
  /\ promise' = (promise /\ ~Confirm)
  (* Retired before the confirmation goes out, unless NoRetire.           *)
  /\ pdisk' = IF Confirm /\ ~NoRetire THEN FALSE ELSE pdisk
  /\ blk' = [d \in Members |-> IF d \in Landed
                                 THEN [c |-> tick + 1, w |-> Cur, conf |-> ~promise']
                                 ELSE blk[d]]
  /\ pubs' = IF NetOK THEN {Sent} ELSE PubsNow
  /\ na' = IF ~(oUp /\ serving) \/ AliveNow THEN 0 ELSE na + 1
  /\ serving' = (serving /\ oUp /\ (AliveNow \/ na + 1 < L))
  (* T's pass: the set drives it reaches.                                  *)
  /\ LET R == (S \cap tpath) \ dead
         sign == \E d \in R : blk'[d].c # base[d]
         nb == CHOOSE d \in R : \A e \in R : Newer(d, e)
         (* Route (a): every set drive of its list read; route (b): TakeT. *)
         cov == \/ (tW \cap S # {} /\ tW \cap S \subseteq R)
                \/ Cardinality(R) >= TakeT
         freed == IF EarlyRelease THEN sign \/ NetOK
                  ELSE (NetOK /\ ~promise') \/ \E d \in R : blk'[d].conf
     IN IF ~tUp \/ took THEN UNCHANGED <<base, sil, tW, tWc, bound>>
        ELSE /\ base' = [d \in Members |-> IF d \in R THEN blk'[d].c ELSE base[d]]
             /\ bound' = (bound /\ ~freed)
             /\ IF net /\ oUp
                  THEN sil' = 0 /\ tW' = Cur /\ tWc' = tick + 1
                ELSE IF sign
                  THEN /\ sil' = 0
                       /\ IF blk'[nb].c > tWc THEN tW' = blk'[nb].w /\ tWc' = blk'[nb].c
                                              ELSE UNCHANGED <<tW, tWc>>
                ELSE /\ sil' = IF cov /\ ~bound THEN sil + 1 ELSE 0
                     /\ UNCHANGED <<tW, tWc>>
  /\ UNCHANGED <<ver, top, opath, tpath, dead, fenced, net, ackd, oUp, tUp, backd,
                 took, got, faults, regained>>

(* T acknowledges the list it holds in its slot on a set drive (a guest   *)
(* key; 10.7, 13.2). Modelled only with the networks down: with one up,  *)
(* the network acknowledgement already resets pubs each round.            *)
TAck(d) ==
  /\ DiskAck /\ ~net /\ tUp /\ ~took /\ d \in (S \cap tpath) \ dead /\ ackd[d] < tWc
  /\ ackd' = [ackd EXCEPT ![d] = tWc]
  /\ UNCHANGED <<ver, top, opath, tpath, dead, fenced, net, blk, pubs, oUp, serving, na,
                 tUp, base, sil, tW, tWc, promise, pdisk, backd, bound, took, got, tick, faults, regained>>
(* NoRetire: O retires the record only in a later step, after sending.    *)
ORetire ==
  /\ pdisk /\ ~promise /\ pdisk' = FALSE
  /\ UNCHANGED <<ver, top, opath, tpath, dead, fenced, net, blk, pubs, ackd, oUp, serving, na,
                 tUp, base, sil, tW, tWc, promise, backd, bound, took, got, tick, faults, regained>>
(* T, bound, announces its return on a set drive.                          *)
TBack(d) ==
  /\ ~net /\ tUp /\ bound /\ d \in (S \cap tpath) \ dead /\ d \notin backd
  /\ backd' = backd \cup {d}
  /\ UNCHANGED <<ver, top, opath, tpath, dead, fenced, net, blk, pubs, ackd, oUp, serving, na,
                 tUp, base, sil, tW, tWc, promise, pdisk, bound, took, got, tick, faults, regained>>

(* ZFS on T imports the newest write it can read on enough members.        *)
Readable(X) == {v \in {ver[d] : d \in X} : Runs({d \in X : ver[d] >= v})}
Imports(X) == IF Readable(X) = {} THEN 0 ELSE CHOOSE v \in Readable(X) : \A w \in Readable(X) : w <= v
TReach == tpath \ dead
TakeG ==
  CASE Take = "strict" -> tW \subseteq TReach
    [] Take = "loose"  -> Cardinality(tW \cap TReach) >= Need
TakeOver ==
  /\ tUp /\ ~took /\ ~bound /\ sil >= H /\ Readable(TReach) # {} /\ TakeG
  /\ took' = TRUE /\ got' = Imports(TReach) /\ fenced' = TReach
  /\ UNCHANGED <<ver, top, opath, tpath, dead, net, blk, pubs, ackd, oUp, serving, na,
                 tUp, base, sil, tW, tWc, promise, pdisk, backd, bound, tick, faults, regained>>

(* T, down from the start (TDown), starts: it keeps the W on its boot     *)
(* disk, and its first read sets the baselines, showing no change.         *)
TBoot ==
  /\ ~tUp /\ tUp' = TRUE /\ sil' = 0
  /\ base' = [d \in Members |-> IF d \in (S \cap tpath) \ dead THEN blk[d].c ELSE base[d]]
  /\ UNCHANGED <<ver, top, opath, tpath, dead, fenced, net, blk, pubs, ackd, oUp, serving, na,
                 tW, tWc, promise, pdisk, backd, bound, took, got, tick, faults, regained>>

(* Faults.                                                                 *)
Fault(v) == faults < MaxFaults /\ faults' = faults + 1 /\ v
NetDown == net /\ Fault(net' = FALSE)
  /\ UNCHANGED <<ver, top, opath, tpath, dead, fenced, blk, pubs, ackd, oUp, serving, na,
                 tUp, base, sil, tW, tWc, promise, pdisk, backd, bound, took, got, tick, regained>>
(* O's agent restarts; the pool goes on serving. The exemption is what   *)
(* its boot disk records.                                                  *)
ORestart == Planned /\ oUp /\ Fault(promise' = pdisk)
  /\ UNCHANGED <<ver, top, opath, tpath, dead, fenced, net, blk, pubs, ackd, oUp, serving, na,
                 tUp, base, sil, tW, tWc, pdisk, backd, bound, took, got, tick, regained>>
Crash == oUp /\ Fault(oUp' = FALSE)
  /\ UNCHANGED <<ver, top, opath, tpath, dead, fenced, net, blk, pubs, ackd, serving, na,
                 tUp, base, sil, tW, tWc, promise, pdisk, backd, bound, took, got, tick, regained>>
Die(d) == d \notin dead /\ Fault(dead' = dead \cup {d})
  /\ UNCHANGED <<ver, top, opath, tpath, fenced, net, blk, pubs, ackd, oUp, serving, na,
                 tUp, base, sil, tW, tWc, promise, pdisk, backd, bound, took, got, tick, regained>>
OLose(d) == d \in opath /\ Fault(opath' = opath \ {d})
  /\ UNCHANGED <<ver, top, tpath, dead, fenced, net, blk, pubs, ackd, oUp, serving, na,
                 tUp, base, sil, tW, tWc, promise, pdisk, backd, bound, took, got, tick, regained>>
TLose(d) == d \in tpath /\ ~took /\ Fault(tpath' = tpath \ {d})
  /\ UNCHANGED <<ver, top, opath, dead, fenced, net, blk, pubs, ackd, oUp, serving, na,
                 tUp, base, sil, tW, tWc, promise, pdisk, backd, bound, took, got, tick, regained>>
(* O reaches a member again; ZFS resilvers it and writes to it.           *)
ORegain(d) ==
  /\ Rejoin /\ oUp /\ serving /\ d \notin opath /\ d \notin dead
  /\ opath' = opath \cup {d} /\ ver' = [ver EXCEPT ![d] = top] /\ regained' = TRUE
  /\ UNCHANGED <<top, tpath, dead, fenced, net, blk, pubs, ackd, oUp, serving, na,
                 tUp, base, sil, tW, tWc, promise, pdisk, backd, bound, took, got, tick, faults>>

Next ==
  \/ Write \/ Tick \/ TakeOver \/ NetDown \/ Crash \/ TBoot \/ ORestart \/ ORetire
  \/ \E d \in Members : Die(d) \/ OLose(d) \/ TLose(d) \/ ORegain(d) \/ TAck(d) \/ TBack(d)

Spec == Init /\ [][Next]_vars

NoTwoServing == took => ~(oUp /\ serving)
NoLostWrite == took => got = top
DeathsDontStop ==
  (oUp /\ opath = Members /\ ~regained /\ fenced = {} /\ Runs(Members \ dead)) => serving
=============================================================================
