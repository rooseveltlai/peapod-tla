---------------------------- MODULE FirstLanding ----------------------------
(***************************************************************************)
(* The first landing of a take (protocol 11.2 step 2b; sixteenth review    *)
(* B5). B serves pool Q, whose heartbeat set is drive q, and takes pool P  *)
(* from a silent A; P's members are p1 and p2, and its heartbeat set is   *)
(* SetP. No network answers, so B is alive only by its landings: in each  *)
(* round, on a set drive of every pool in its liveness decision (10.7).   *)
(* A pool beat lands only on a drive B holds.                              *)
(*                                                                         *)
(* The rule: P enters the decision at B's first preempt, which is on a    *)
(* set drive (it leads 8.7's order for this take); B lands P's beat there *)
(* within one round of it, or issues nothing more for P and abandons it    *)
(* before that round ends, so Q keeps its standing. B's agent loop runs   *)
(* faster than a round: a round does not end while B owes an abandonment. *)
(*                                                                         *)
(* Faults: a command to a drive hangs (never completes), or a drive fails *)
(* (B can no longer write it), at most MaxFaults.                         *)
(*                                                                         *)
(* Mutants: IdOrder (the first preempt is on p1, the first member by       *)
(* identity, whatever the set) with StrictEntry (a landing required at    *)
(* the entry step itself: every attempt in that order is refused, an       *)
(* availability failure the witness shows); IdOrder with ReachCount (B    *)
(* counts reaching a set drive as enough and does not abandon: if the     *)
(* next command hangs, B is not alive by the drives and Q loses its       *)
(* standing).                                                              *)
(***************************************************************************)
EXTENDS Naturals, FiniteSets

CONSTANTS SetP, MaxFaults, IdOrder, StrictEntry, ReachCount

PMem == {"p1", "p2"}
Drives == PMem \cup {"q"}

VARIABLES
  held,     \* members of P B holds (preempt completed)
  pend,     \* the drive with B's outstanding command, or "none"
  inDec,    \* P is in B's liveness decision
  age,      \* rounds since P entered: 0 this round, 1 the next
  landed,   \* drives B's pool beats landed on this round
  pland,    \* B has landed P's beat on a set drive since P entered
  done,     \* "taking", "taken", "abandoned"
  hung, failed, faults,
  bad       \* a round ended with B not alive by the drives while Q's set drive was healthy

vars == <<held, pend, inDec, age, landed, pland, done, hung, failed, faults, bad>>

Init == held = {} /\ pend = "none" /\ inDec = FALSE /\ age = 0 /\ landed = {}
        /\ pland = FALSE /\ done = "taking" /\ hung = {} /\ failed = {} /\ faults = 0 /\ bad = FALSE

First == IF IdOrder THEN "p1" ELSE CHOOSE d \in SetP : TRUE
Next1 == IF held = {} THEN First ELSE CHOOSE d \in PMem \ held : TRUE
(* What B believes keeps it alive on P (its own check).                   *)
(* Its check at the round's end: P's beat landed on a set drive this     *)
(* round (ReachCount: a set drive merely not failed).                      *)
OwesNothing == ~inDec \/ landed \cap SetP # {} \/ (ReachCount /\ SetP \cap failed = {})

(* B issues the next preempt; the first one brings P into the decision,   *)
(* and with StrictEntry only if it lands at once (impossible: a beat      *)
(* needs the drive held first).                                            *)
Preempt ==
  /\ done = "taking" /\ pend = "none" /\ held # PMem
  /\ held = {} /\ StrictEntry => First \in held   \* never true: refused
  /\ pend' = Next1
  /\ inDec' = TRUE
  /\ age' = IF inDec THEN age ELSE 0
  /\ UNCHANGED <<held, landed, pland, done, hung, failed, faults, bad>>
Complete ==
  /\ pend # "none" /\ pend \notin hung
  /\ held' = held \cup {pend} /\ pend' = "none"
  /\ UNCHANGED <<inDec, age, landed, pland, done, hung, failed, faults, bad>>
(* A pool beat on a set drive B holds (or q, which it serves).             *)
Beat(d) ==
  /\ d \notin failed /\ d \notin hung /\ d \notin landed
  /\ d = "q" \/ (inDec /\ d \in held \cap SetP)
  /\ landed' = landed \cup {d}
  /\ pland' = (pland \/ (d \in SetP /\ inDec))
  /\ UNCHANGED <<held, pend, inDec, age, done, hung, failed, faults, bad>>
Import ==
  /\ done = "taking" /\ held = PMem /\ pland
  /\ done' = "taken"
  /\ UNCHANGED <<held, pend, inDec, age, landed, pland, hung, failed, faults, bad>>
(* Abandon: P leaves the decision at once (no copy, no job); what B holds *)
(* is cleanup (11.6), not a hold.                                          *)
Abandon ==
  /\ done = "taking" /\ inDec /\ landed \cap SetP = {}
  /\ inDec' = FALSE /\ done' = "abandoned"
  /\ UNCHANGED <<held, pend, age, landed, pland, hung, failed, faults, bad>>
(* The round ends. B's loop has met what it owes: by its second round in   *)
(* the decision P has landed, or B has abandoned it (by its own check).   *)
(* The truth: B is alive iff it landed on q and, for P in the decision    *)
(* past its entry round, on a set drive of P.                              *)
Tick ==
  /\ "q" \notin failed \cup hung => "q" \in landed
  /\ inDec => \A d \in (held \cap SetP) \ (failed \cup hung) : d \in landed
  /\ (inDec /\ age >= 1) => OwesNothing
  /\ LET aliveP == ~inDec \/ age = 0 \/ landed \cap SetP # {}
     IN bad' = (bad \/ (done = "taking" /\ "q" \notin failed \cup hung /\ ~aliveP))
  /\ age' = IF inDec THEN 1 ELSE 0
  /\ landed' = {}
  /\ UNCHANGED <<held, pend, inDec, pland, done, hung, failed, faults>>
Hang(d) == d \in PMem /\ faults < MaxFaults /\ hung' = hung \cup {d} /\ faults' = faults + 1
  /\ UNCHANGED <<held, pend, inDec, age, landed, pland, done, failed, bad>>
Fail(d) == d \in PMem /\ faults < MaxFaults /\ failed' = failed \cup {d} /\ faults' = faults + 1
  /\ UNCHANGED <<held, pend, inDec, age, landed, pland, done, hung, bad>>

Next == \/ Preempt \/ Complete \/ Import \/ Abandon \/ Tick
        \/ \E d \in Drives : Beat(d) \/ Hang(d) \/ Fail(d)

Spec == Init /\ [][Next]_vars

QKeepsStanding == ~bad
(* Witness, expected violated: P is taken.                                *)
NoTake == done # "taken"
=============================================================================
