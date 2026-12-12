---------------------------- MODULE SetChange ----------------------------
(***************************************************************************)
(* Changing a pool's heartbeat set (shared-storage 10.7, set changes;      *)
(* review of 2026-12-11, J5).                                              *)
(*                                                                         *)
(* The writer W serves the pool and writes its round on the set; the      *)
(* reader R counts W silent from the set. Old set S0, new set S1, set     *)
(* vdevs that can lose F0 and F1 drives: W is alive on a set when its     *)
(* round landed on F + 1 of it, and R reads it silent when it read        *)
(* |S| - F of it unchanged (10.7). The two counts meet on a drive of a    *)
(* set as long as both use that set; the change must never leave W alive *)
(* on one set while R reads the other.                                     *)
(*                                                                         *)
(* The steps, each recorded on the head's boot disk before its message is *)
(* sent (a restart keeps them):                                            *)
(*   1. W proposes S1 (over a network; messages may be lost);             *)
(*   2. R records "both" and confirms: from now it reads both sets, and    *)
(*      counts W silent only when silent on both;                          *)
(*   3. W, confirmed, records "new" and writes S1 only: it never writes    *)
(*      two sets, so the five-drive bound holds through a change;          *)
(*   4. R, reading on S1 a round W wrote once it had moved (the round's    *)
(*      block says so), records "new" and reads S1 only.                   *)
(* A restart forgets the baselines: R reads a set silent only once it has *)
(* read it since it started. A first version had W write both sets until *)
(* R had a baseline on S1; this model showed that step adds nothing.     *)
(*                                                                         *)
(* Mutants: ReaderFirst (R reads only S1 as soon as it confirms);          *)
(* LooseSwitch (R moves on any round of W's that landed on S1, though W   *)
(* has not moved: the sets may share a drive).                            *)
(***************************************************************************)
EXTENDS Naturals, FiniteSets

CONSTANTS Drives, S0, S1, F0, F1, ReaderFirst, LooseSwitch

ASSUME S0 \subseteq Drives /\ S1 \subseteq Drives
ASSUME F0 < Cardinality(S0) /\ F1 < Cardinality(S1)

VARIABLES
  ws,       \* W's recorded state: "old", "new"
  rs,       \* R's recorded state: "old", "both", "new"
  msgs,     \* messages in flight: subset of {"propose", "confirm"}
  base,     \* the drives R has read since its last start
  landed,   \* the drives W's latest round landed on
  aliveR,   \* W's latest round made it alive, by W's state then
  silentP,  \* R's latest pass, made after that round, read W silent
  fresh,    \* R has made a pass since W's latest round
  roundSt   \* W's state when it wrote its latest round (the round's block says it)

vars == <<ws, rs, msgs, base, landed, aliveR, silentP, fresh, roundSt>>

Set(st) == CASE st = "old" -> S0 [] st = "both" -> S0 \cup S1 [] st = "new" -> S1

AliveOnSet(L, S, f) == Cardinality(L \cap S) >= f + 1
AliveBy(L, st) == CASE st = "old"  -> AliveOnSet(L, S0, F0)
                    [] st = "new"  -> AliveOnSet(L, S1, F1)

(* Read unchanged: read now, read before (a baseline), not landed on.    *)
SilentOnSet(U, S, f) == Cardinality(U \cap S) >= Cardinality(S) - f
SilentBy(U, st) == CASE st = "old"  -> SilentOnSet(U, S0, F0)
                     [] st = "both" -> SilentOnSet(U, S0, F0) /\ SilentOnSet(U, S1, F1)
                     [] st = "new"  -> SilentOnSet(U, S1, F1)

Init ==
  /\ ws = "old" /\ rs = "old" /\ msgs = {}
  /\ base = S0 /\ landed = {} /\ aliveR = FALSE /\ silentP = FALSE /\ fresh = FALSE
  /\ roundSt = "old"

(* W writes a round: it lands on any part of the set it writes (paths may *)
(* be lost).                                                              *)
Round ==
  \E L \in SUBSET Set(ws) :
    /\ landed' = L /\ aliveR' = AliveBy(L, ws) /\ fresh' = FALSE /\ roundSt' = ws
    /\ UNCHANGED <<ws, rs, msgs, base, silentP>>
(* R makes a pass over any part of the drives it reads: a drive the round *)
(* landed on shows a change; one read before and not landed on reads      *)
(* unchanged. A read makes a baseline for the next pass.                  *)
Pass ==
  \E Rd \in SUBSET Set(rs) :
    /\ silentP' = (Rd \cap landed = {} /\ SilentBy((Rd \cap base) \ landed, rs))
    /\ base' = base \cup Rd /\ fresh' = TRUE
    /\ UNCHANGED <<ws, rs, msgs, landed, aliveR, roundSt>>

Propose ==
  /\ ws = "old" /\ rs = "old" /\ "propose" \notin msgs
  /\ msgs' = msgs \cup {"propose"}
  /\ UNCHANGED <<ws, rs, base, landed, aliveR, silentP, fresh, roundSt>>
RConfirm ==
  /\ "propose" \in msgs /\ rs = "old"
  /\ rs' = IF ReaderFirst THEN "new" ELSE "both"
  /\ msgs' = (msgs \ {"propose"}) \cup {"confirm"}
  /\ UNCHANGED <<ws, base, landed, aliveR, silentP, fresh, roundSt>>
WNew ==
  /\ "confirm" \in msgs /\ ws = "old"
  /\ ws' = "new" /\ msgs' = msgs \ {"confirm"}
  /\ UNCHANGED <<rs, base, landed, aliveR, silentP, fresh, roundSt>>
(* R reads W's round on S1 marked "new": a round W wrote once it had      *)
(* moved, landed on S1 (found by this model: a round of the old set on a  *)
(* drive the two sets share does not say W has moved).                    *)
RNew ==
  /\ rs = "both" /\ (roundSt = "new" \/ LooseSwitch) /\ landed \cap S1 # {}
  /\ rs' = "new"
  /\ UNCHANGED <<ws, msgs, base, landed, aliveR, silentP, fresh, roundSt>>
Lose ==
  \E m \in msgs : msgs' = msgs \ {m} /\ UNCHANGED <<ws, rs, base, landed, aliveR, silentP, fresh, roundSt>>
(* A restart of R forgets its baselines.                                   *)
RRestart ==
  /\ base' = {} /\ fresh' = FALSE
  /\ UNCHANGED <<ws, rs, msgs, landed, aliveR, silentP, roundSt>>

Next == Round \/ Pass \/ Propose \/ RConfirm \/ WNew \/ RNew
        \/ Lose \/ RRestart

Spec == Init /\ [][Next]_vars

(* Never: R's pass, made after W's round, reads W silent while that round *)
(* kept W alive.                                                          *)
NeverAliveAndSilent == ~(fresh /\ aliveR /\ silentP)
=============================================================================
