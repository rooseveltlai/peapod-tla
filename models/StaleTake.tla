---------------------------- MODULE StaleTake ----------------------------
(***************************************************************************)
(* The taker's reach guard (shared-storage 11.2, step 2a; the user's       *)
(* decision of 2026-12-11, review of 2026-12-11, J3).                      *)
(*                                                                         *)
(* One vdev of N members that ZFS runs with N - F of them. B serves it:    *)
(* it writes to the members it reaches that are up to date, and a write is *)
(* acknowledged once it is on N - F of them. A member B loses falls        *)
(* behind; one it reaches again is brought up to date (resilvered) before  *)
(* it counts. B reports W, the members that hold its newest write, now    *)
(* and then: those it writes to, and a member it lost that no write has   *)
(* passed by yet (the agent keeps a lost member in W until the pool       *)
(* commits a transaction group without it). The                           *)
(* report A has may be old (both networks down, or B crashed before the    *)
(* next one). B crashes; A, which reaches its own members, takes the vdev *)
(* over when the guard lets it, and ZFS imports the newest data A can     *)
(* read on N - F members.                                                  *)
(*                                                                         *)
(* NoLostWrite: what A imports holds every write B acknowledged.          *)
(*                                                                         *)
(* Rule = "strict" (the protocol): A reaches every member of B's last     *)
(* report. "loose": A reaches N - F of them. "txg": the guard first        *)
(* proposed in todo.md (A's newest data is no older than B's last report, *)
(* and A reaches a member the report did not call lost).                   *)
(*                                                                         *)
(* Prompt (2026-12-24, the user's question whether "enough drives of the *)
(* list" could replace "every drive"): every write's report, naming the   *)
(* members it lands on, reaches A with the write; TRUE is that            *)
(* assumption, under which the "loose" rule (N - F members of the report  *)
(* reached) is checked; FALSE is the protocol's report, made after the   *)
(* fact. A report between writes names the members holding the newest   *)
(* write either way.                                                       *)
(* Adopted as "enough" (2026-12-24), its losses accepted as on one      *)
(* server; a member can also miss a write and stay online without ZFS    *)
(* recording it, which this model does not represent.                    *)
(*                                                                         *)
(* JoinReported: a member that joins B's writes is in B's report before   *)
(* B writes to it alone. TRUE is the protocol's assumption, B's report    *)
(* coming within a second of a member rejoining; FALSE shows the residual *)
(* it leaves (section 7).                                                  *)
(***************************************************************************)
EXTENDS Naturals, FiniteSets

CONSTANTS Members, F, Rule, JoinReported, Prompt, MaxVer, MaxFaults

ASSUME Rule \in {"strict", "loose", "txg"}

N == Cardinality(Members)
Need == N - F

VARIABLES
  ver,      \* [Members -> 0..MaxVer]: the newest write each member holds
  top,      \* the newest write B acknowledged
  wset,     \* the members B writes to (ZFS's online members)
  bpath,    \* members B reaches
  apath,    \* members A reaches
  rep,      \* B's last report of W, the members holding its newest write
  repTop,   \* the newest write when B made that report
  bUp,      \* B is running
  took,     \* A has imported the vdev
  got,      \* the newest write A imported with
  faults

vars == <<ver, top, wset, bpath, apath, rep, repTop, bUp, took, got, faults>>

Init ==
  /\ ver = [d \in Members |-> 0] /\ top = 0
  /\ wset = Members /\ bpath = Members /\ apath = Members
  /\ rep = Members /\ repTop = 0
  /\ bUp = TRUE /\ took = FALSE /\ got = 0 /\ faults = 0

(* B writes and acknowledges, if enough members take the write.           *)
Write ==
  /\ bUp /\ top < MaxVer
  /\ Cardinality(wset) >= Need
  /\ top' = top + 1
  /\ ver' = [d \in Members |-> IF d \in wset THEN top + 1 ELSE ver[d]]
  (* Prompt: the write's report, naming its members, lands with it.       *)
  /\ IF Prompt THEN rep' = wset /\ repTop' = top + 1
                ELSE UNCHANGED <<rep, repTop>>
  /\ UNCHANGED <<wset, bpath, apath, bUp, took, got, faults>>

(* B reports W, the members holding its newest write. Reporting only the  *)
(* members it writes to fails: a pool that loses every member stops       *)
(* writing, its report empties, and A takes a stale member (found by this  *)
(* model, 2026-12-11).                                                     *)
Cur == {d \in Members : ver[d] = top}
Report ==
  /\ bUp /\ <<rep, repTop>> # <<Cur, top>>
  /\ rep' = Cur /\ repTop' = top
  /\ UNCHANGED <<ver, top, wset, bpath, apath, bUp, took, got, faults>>

(* Faults: a path of B or of A is lost, or comes back.                     *)
BLose(d) ==
  /\ bUp /\ faults < MaxFaults /\ d \in bpath
  /\ bpath' = bpath \ {d} /\ wset' = wset \ {d} /\ faults' = faults + 1
  /\ UNCHANGED <<ver, top, apath, rep, repTop, bUp, took, got>>
ALose(d) ==
  /\ faults < MaxFaults /\ d \in apath /\ ~took
  /\ apath' = apath \ {d} /\ faults' = faults + 1
  /\ UNCHANGED <<ver, top, wset, bpath, rep, repTop, bUp, took, got>>
(* B reaches a member again; ZFS resilvers it, then writes to it. With    *)
(* JoinReported, B's report names it first.                               *)
BRejoin(d) ==
  /\ bUp /\ d \notin bpath
  /\ bpath' = bpath \cup {d} /\ wset' = wset \cup {d}
  /\ ver' = [ver EXCEPT ![d] = top]
  /\ IF JoinReported THEN rep' = rep \cup {d} /\ repTop' = repTop
                     ELSE UNCHANGED <<rep, repTop>>
  /\ UNCHANGED <<top, apath, bUp, took, got, faults>>

Crash ==
  /\ bUp /\ bUp' = FALSE
  /\ UNCHANGED <<ver, top, wset, bpath, apath, rep, repTop, took, got, faults>>

Newest(S) == IF S = {} THEN 0 ELSE CHOOSE v \in {ver[d] : d \in S} : \A e \in S : ver[e] <= v
(* ZFS on A imports the newest write it can read on N - F members; with   *)
(* fewer than N - F members it cannot import at all.                       *)
Readable(S) == {v \in {ver[d] : d \in S} : Cardinality({d \in S : ver[d] >= v}) >= Need}
Imports(S) == IF Readable(S) = {} THEN 0
              ELSE CHOOSE v \in Readable(S) : \A w \in Readable(S) : w <= v

Guard ==
  CASE Rule = "strict" -> rep \subseteq apath
    [] Rule = "loose"  -> Cardinality(rep \cap apath) >= Need
    [] Rule = "txg"    -> Newest(apath) >= repTop /\ apath \cap rep # {}

Take ==
  /\ ~bUp /\ ~took
  /\ Cardinality(apath) >= Need
  /\ Guard
  /\ took' = TRUE /\ got' = Imports(apath)
  /\ UNCHANGED <<ver, top, wset, bpath, apath, rep, repTop, bUp, faults>>

Next ==
  \/ Write \/ Report \/ Crash \/ Take
  \/ \E d \in Members : BLose(d) \/ ALose(d) \/ BRejoin(d)

Spec == Init /\ [][Next]_vars

NoLostWrite == took => got = top
=============================================================================
