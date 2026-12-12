------------------------------ MODULE LiveW --------------------------------
(***************************************************************************)
(* Liveness by the newest-data drives (shared-storage 10.5, 10.7, 11.2;    *)
(* the user's decision of 2026-12-11, after review 4, K9).                 *)
(*                                                                         *)
(* O serves one pool of Members, ZFS running it with Need of them. Its     *)
(* disk heartbeat goes to the set S. Each round O lands its block, with    *)
(* its W in it, on the set drives it reaches. W is the members holding its *)
(* newest write (as in StaleTake: a lost member stays in W until a write   *)
(* passes it by). T, the other head, reads O's block on the set drives it  *)
(* reaches; a block that changed is a sign of life, and brings O's W.      *)
(* With a network up, T hears O and has O's W at once.                    *)
(*                                                                         *)
(* The rule checked (Alive = "pubs"): O is alive while a network answers   *)
(* or, in the round, its block landed on a set drive of every W it         *)
(* published since T last had its W over a network: T may hold any of     *)
(* them. Not alive for L rounds, O stops serving. T takes the pool only   *)
(* after H silent rounds and only if it reaches every drive of the W it    *)
(* holds (the strict rule, 11.2 step 2a). The argument: O, while alive,    *)
(* lands on a drive of T's W; T cannot take without reaching it, and      *)
(* reading it sees the change.                                             *)
(*                                                                         *)
(* NoTwoServing: T never takes while O still serves.                       *)
(* NoLostWrite: what T imports holds every write O acknowledged (fails    *)
(* only by section 7's rejoin gap: a drive that joins and the drives T    *)
(* knows of lost before the next round).                                   *)
(* DeathsDontStop: with drives dying and no path lost or regained, O      *)
(* keeps serving while ZFS can run the pool (10.5's cost removed).        *)
(*                                                                         *)
(* Mutants: Alive = "current" (a drive of O's newest W only), "any" (any   *)
(* set drive); Take = "loose" (T reaches Need drives of its W).            *)
(***************************************************************************)
EXTENDS Naturals, FiniteSets

CONSTANTS Members, S, F, Alive, Take, L, H, MaxVer, MaxTick, MaxFaults,
          TDown, Rejoin

ASSUME S \subseteq Members /\ Alive \in {"pubs", "current", "any"}
ASSUME Take \in {"strict", "loose"} /\ H > L

N == Cardinality(Members)
Need == N - F

VARIABLES
  ver, top,        \* newest write per member; newest acknowledged
  opath, tpath,    \* members O, T reach
  dead,            \* members that died
  fenced,          \* members T preempted when it took the pool
  net,             \* a network between O and T answers
  blk,             \* [Members -> [c, w]]: O's last block landed there
  pubs,            \* the Ws O published that T may hold
  oUp, serving, na,\* O running; O serving; rounds O has not been alive
  tUp, base, sil, tW, tWc,  \* T: baselines, silent rounds, the W it holds and its round
  took, got,       \* T imported the pool, and the newest write it got
  tick, faults, regained

vars == <<ver, top, opath, tpath, dead, fenced, net, blk, pubs, oUp, serving, na,
          tUp, base, sil, tW, tWc, took, got, tick, faults, regained>>

Cur == {d \in Members : ver[d] = top}

Init ==
  /\ ver = [d \in Members |-> 0] /\ top = 0
  /\ opath = Members /\ tpath = Members /\ dead = {} /\ fenced = {}
  /\ net = TRUE
  /\ blk = [d \in Members |-> [c |-> 0, w |-> Members]]
  /\ pubs = {Members}
  /\ oUp = TRUE /\ serving = TRUE /\ na = 0
  /\ tUp = ~TDown /\ base = [d \in Members |-> 0] /\ sil = 0
  /\ tW = Members /\ tWc = 0
  /\ took = FALSE /\ got = 0
  /\ tick = 0 /\ faults = 0 /\ regained = FALSE

OW == (opath \ dead) \ fenced      \* the members O's writes reach

(* O writes and acknowledges a write that reaches Need members.            *)
Write ==
  /\ oUp /\ serving /\ top < MaxVer /\ Cardinality(OW) >= Need
  /\ top' = top + 1
  /\ ver' = [d \in Members |-> IF d \in OW THEN top + 1 ELSE ver[d]]
  /\ UNCHANGED <<opath, tpath, dead, fenced, net, blk, pubs, oUp, serving, na,
                 tUp, base, sil, tW, tWc, took, got, tick, faults, regained>>

(* One round: O lands its block, judges itself; then T reads.              *)
Landed == IF oUp /\ serving THEN (S \cap opath) \ (dead \cup fenced) ELSE {}
(* A network answers only while T runs.                                   *)
NetOK == net /\ tUp
AliveNow ==
  \/ NetOK
  \/ CASE Alive = "pubs"    -> \A w \in pubs : w \cap S \cap Landed # {}
       [] Alive = "current" -> Cur \cap S \cap Landed # {}
       [] Alive = "any"     -> Landed # {}
Newer(d, e) == blk'[d].c >= blk'[e].c
Tick ==
  /\ tick < MaxTick
  /\ tick' = tick + 1
  /\ blk' = [d \in Members |-> IF d \in Landed THEN [c |-> tick + 1, w |-> Cur] ELSE blk[d]]
  /\ pubs' = IF NetOK THEN {Cur} ELSE IF Landed # {} THEN pubs \cup {Cur} ELSE pubs
  /\ na' = IF ~(oUp /\ serving) \/ AliveNow THEN 0 ELSE na + 1
  /\ serving' = (serving /\ oUp /\ (AliveNow \/ na + 1 < L))
  (* T's pass: the set drives it reaches.                                  *)
  /\ LET R == (S \cap tpath) \ dead
         sign == \E d \in R : blk'[d].c # base[d]
         nb == CHOOSE d \in R : \A e \in R : Newer(d, e)
     IN IF ~tUp \/ took THEN UNCHANGED <<base, sil, tW, tWc>>
        ELSE /\ base' = [d \in Members |-> IF d \in R THEN blk'[d].c ELSE base[d]]
             /\ IF net /\ oUp
                  THEN sil' = 0 /\ tW' = Cur /\ tWc' = tick + 1
                ELSE IF sign
                  THEN /\ sil' = 0
                       /\ IF blk'[nb].c > tWc THEN tW' = blk'[nb].w /\ tWc' = blk'[nb].c
                                              ELSE UNCHANGED <<tW, tWc>>
                ELSE sil' = sil + 1 /\ UNCHANGED <<tW, tWc>>
  /\ UNCHANGED <<ver, top, opath, tpath, dead, fenced, net, oUp, tUp, took, got, faults, regained>>

(* ZFS on T imports the newest write it can read on Need members.          *)
Readable(X) == {v \in {ver[d] : d \in X} : Cardinality({d \in X : ver[d] >= v}) >= Need}
Imports(X) == IF Readable(X) = {} THEN 0 ELSE CHOOSE v \in Readable(X) : \A w \in Readable(X) : w <= v
TReach == tpath \ dead
TakeG ==
  CASE Take = "strict" -> tW \subseteq TReach
    [] Take = "loose"  -> Cardinality(tW \cap TReach) >= Need
TakeOver ==
  /\ tUp /\ ~took /\ sil >= H /\ Readable(TReach) # {} /\ TakeG
  /\ took' = TRUE /\ got' = Imports(TReach) /\ fenced' = TReach
  /\ UNCHANGED <<ver, top, opath, tpath, dead, net, blk, pubs, oUp, serving, na,
                 tUp, base, sil, tW, tWc, tick, faults, regained>>

(* T, down from the start (TDown), starts: it keeps the W on its boot     *)
(* disk, and its first read sets the baselines, showing no change.         *)
TBoot ==
  /\ ~tUp /\ tUp' = TRUE /\ sil' = 0
  /\ base' = [d \in Members |-> IF d \in (S \cap tpath) \ dead THEN blk[d].c ELSE base[d]]
  /\ UNCHANGED <<ver, top, opath, tpath, dead, fenced, net, blk, pubs, oUp, serving, na,
                 tW, tWc, took, got, tick, faults, regained>>

(* Faults.                                                                 *)
Fault(v) == faults < MaxFaults /\ faults' = faults + 1 /\ v
NetDown == net /\ Fault(net' = FALSE)
  /\ UNCHANGED <<ver, top, opath, tpath, dead, fenced, blk, pubs, oUp, serving, na,
                 tUp, base, sil, tW, tWc, took, got, tick, regained>>
Crash == oUp /\ Fault(oUp' = FALSE)
  /\ UNCHANGED <<ver, top, opath, tpath, dead, fenced, net, blk, pubs, serving, na,
                 tUp, base, sil, tW, tWc, took, got, tick, regained>>
Die(d) == d \notin dead /\ Fault(dead' = dead \cup {d})
  /\ UNCHANGED <<ver, top, opath, tpath, fenced, net, blk, pubs, oUp, serving, na,
                 tUp, base, sil, tW, tWc, took, got, tick, regained>>
OLose(d) == d \in opath /\ Fault(opath' = opath \ {d})
  /\ UNCHANGED <<ver, top, tpath, dead, fenced, net, blk, pubs, oUp, serving, na,
                 tUp, base, sil, tW, tWc, took, got, tick, regained>>
TLose(d) == d \in tpath /\ ~took /\ Fault(tpath' = tpath \ {d})
  /\ UNCHANGED <<ver, top, opath, dead, fenced, net, blk, pubs, oUp, serving, na,
                 tUp, base, sil, tW, tWc, took, got, tick, regained>>
(* O reaches a member again; ZFS resilvers it and writes to it.           *)
ORegain(d) ==
  /\ Rejoin /\ oUp /\ serving /\ d \notin opath /\ d \notin dead
  /\ opath' = opath \cup {d} /\ ver' = [ver EXCEPT ![d] = top] /\ regained' = TRUE
  /\ UNCHANGED <<top, tpath, dead, fenced, net, blk, pubs, oUp, serving, na,
                 tUp, base, sil, tW, tWc, took, got, tick, faults>>

Next ==
  \/ Write \/ Tick \/ TakeOver \/ NetDown \/ Crash \/ TBoot
  \/ \E d \in Members : Die(d) \/ OLose(d) \/ TLose(d) \/ ORegain(d)

Spec == Init /\ [][Next]_vars

NoTwoServing == took => ~(oUp /\ serving)
NoLostWrite == took => got = top
DeathsDontStop ==
  (oUp /\ opath = Members /\ ~regained /\ fenced = {}
       /\ Cardinality(Members \ dead) >= Need) => serving
=============================================================================
