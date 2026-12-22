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
(* Configurations *_w date from the rule of 2026-12-11 (F = 0); since    *)
(* the thresholds replaced F they check the same rule as the others.      *)
(*                                                                         *)
(* Review 4, K8: proposals and confirmations are sent again until          *)
(* answered (a lost confirmation does not stall the change), and the      *)
(* pool may change owner during a change (Swap): the new owner, if R was  *)
(* reading both sets, writes for both (since review 6, see below) until  *)
(* the change ends by agreement; it is alive only when alive on each. The old owner returns as the reader  *)
(* in the state it recorded, its baselines lost.                           *)
(*                                                                         *)
(* Since review 7 (2026-12-12; thresholds removed from this model after  *)
(* review 33, AI9): W is alive on a set when it landed on a drive of the  *)
(* list Lst in that set; R reads a set silent only by route (a), every    *)
(* drive of Lst in the set read unchanged. A set holding no drive of the  *)
(* list gives neither (10.8 reports it). One list: the model's scope is   *)
(* the single list the peer holds. A new owner taking the pool in the middle writes both sets  *)
(* in full (at most ten drives) until the change is finished (S6, the     *)
(* user's decision of 2026-12-22; before, the fewest drives alive on both *)
(* sets, at most five, and the pool held back where none fitted); it is   *)
(* credited only with the drives its round actually landed on. The pool   *)
(* may change owner twice before agreement (review 33, AI9). Mutant       *)
(* SharedOnly: the rule of review 5, the shared drives alone, alive on a  *)
(* landing there.                                                          *)
(*                                                                         *)
(* Mutants: ReaderFirst (R reads only S1 as soon as it confirms);          *)
(* LooseSwitch (R moves on any round of W's that landed on S1, though W   *)
(* has not moved: the sets may share a drive); SwapNew (the new owner,    *)
(* taking the pool while R read both sets, writes S1 alone).              *)
(***************************************************************************)
EXTENDS Naturals, FiniteSets
Max2(a, b) == IF a > b THEN a ELSE b

CONSTANTS Drives, S0, S1, Lst, ReaderFirst, LooseSwitch, Swap, SwapNew, SharedOnly

ASSUME S0 \subseteq Drives /\ S1 \subseteq Drives /\ Lst \subseteq Drives
ASSUME Cardinality(S0) <= 5 /\ Cardinality(S1) <= 5

VARIABLES
  ws,       \* W's recorded state: "old", "both" (after a swap), "new"
  rs,       \* R's recorded state: "old", "both", "new"
  msgs,     \* messages in flight: subset of {"propose", "confirm"}
  base,     \* the drives R has read since its last start
  landed,   \* the drives W's latest round landed on
  aliveR,   \* W's latest round made it alive, by W's state then
  silentP,  \* R's latest pass, made after that round, read W silent
  fresh,    \* R has made a pass since W's latest round
  roundSt,  \* W's state when it wrote its latest round (the round's block says it)
  swapped   \* how many times the pool has changed owner (Swap), at most twice

vars == <<ws, rs, msgs, base, landed, aliveR, silentP, fresh, roundSt, swapped>>

Set(st) == CASE st = "old" -> S0 [] st = "both" -> S0 \cup S1 [] st = "new" -> S1

AliveOnSet(L, S) == L \cap S \cap Lst # {}
(* What the writer writes: its set; after a swap in the middle of a change *)
(* ("both"), both sets in full (S6, 2026-12-22). SharedOnly: the shared    *)
(* drives (review 5, L10).                                                 *)
Both == S0 \cup S1
WSet(st) == IF st # "both" THEN Set(st)
            ELSE IF SharedOnly /\ S0 \cap S1 # {} THEN S0 \cap S1 ELSE Both

AliveBy(L, st) == CASE st = "old"  -> AliveOnSet(L, S0)
                    [] st = "both" -> IF SharedOnly /\ S0 \cap S1 # {}
                                      THEN L \cap S0 \cap S1 \cap Lst # {}
                                      ELSE AliveOnSet(L, S0) /\ AliveOnSet(L, S1)
                    [] st = "new"  -> AliveOnSet(L, S1)

(* Read unchanged: read now, read before (a baseline), not landed on.    *)
(* Route (a) only: every drive of the list in the set.                    *)
SilentOnSet(U, S) == Lst \cap S # {} /\ Lst \cap S \subseteq U
SilentBy(U, st) == CASE st = "old"  -> SilentOnSet(U, S0)
                     [] st = "both" -> SilentOnSet(U, S0) /\ SilentOnSet(U, S1)
                     [] st = "new"  -> SilentOnSet(U, S1)

Init ==
  /\ ws = "old" /\ rs = "old" /\ msgs = {}
  /\ base = S0 /\ landed = {} /\ aliveR = FALSE /\ silentP = FALSE /\ fresh = FALSE
  /\ roundSt = "old" /\ swapped = 0

(* W writes a round: it lands on any part of the set it writes (paths may *)
(* be lost).                                                              *)
Round ==
  \E L \in SUBSET WSet(ws) :
    /\ landed' = L /\ aliveR' = AliveBy(L, ws) /\ fresh' = FALSE /\ roundSt' = ws
    /\ UNCHANGED <<ws, rs, msgs, base, silentP, swapped>>
(* R makes a pass over any part of the drives it reads: a drive the round *)
(* landed on shows a change; one read before and not landed on reads      *)
(* unchanged. A read makes a baseline for the next pass.                  *)
Pass ==
  \E Rd \in SUBSET Set(rs) :
    /\ silentP' = (Rd \cap landed = {} /\ SilentBy((Rd \cap base) \ landed, rs))
    /\ base' = base \cup Rd /\ fresh' = TRUE
    /\ UNCHANGED <<ws, rs, msgs, landed, aliveR, roundSt, swapped>>

(* W proposes, and proposes again until confirmed (K8).                 *)
Propose ==
  /\ ws \in {"old", "both"} /\ "propose" \notin msgs
  /\ msgs' = msgs \cup {"propose"}
  /\ UNCHANGED <<ws, rs, base, landed, aliveR, silentP, fresh, roundSt, swapped>>
(* R confirms each proposal; reading both sets already, or S1 alone when *)
(* the writer took the pool in the middle (Swap), it stays as it is.      *)
RConfirm ==
  /\ "propose" \in msgs
  /\ rs' = IF rs # "old" THEN rs ELSE IF ReaderFirst THEN "new" ELSE "both"
  /\ msgs' = (msgs \ {"propose"}) \cup {"confirm"}
  /\ UNCHANGED <<ws, base, landed, aliveR, silentP, fresh, roundSt, swapped>>
WNew ==
  /\ "confirm" \in msgs /\ ws \in {"old", "both"}
  /\ ws' = "new" /\ msgs' = msgs \ {"confirm"}
  /\ UNCHANGED <<rs, base, landed, aliveR, silentP, fresh, roundSt, swapped>>
(* R reads W's round on S1 marked "new": a round W wrote once it had      *)
(* moved, landed on S1 (found by this model: a round of the old set on a  *)
(* drive the two sets share does not say W has moved).                    *)
RNew ==
  /\ rs = "both" /\ (roundSt = "new" \/ LooseSwitch) /\ landed \cap S1 # {}
  /\ rs' = "new"
  /\ UNCHANGED <<ws, msgs, base, landed, aliveR, silentP, fresh, roundSt, swapped>>
Lose ==
  \E m \in msgs : msgs' = msgs \ {m} /\ UNCHANGED <<ws, rs, base, landed, aliveR, silentP, fresh, roundSt, swapped>>
(* A restart of R forgets its baselines.                                   *)
RRestart ==
  /\ base' = {} /\ fresh' = FALSE
  /\ UNCHANGED <<ws, rs, msgs, landed, aliveR, silentP, roundSt, swapped>>

(* The pool changes owner (a takeover or a planned move), at most twice: R becomes *)
(* the writer, writing the sets it was reading; W becomes the reader of   *)
(* the set it was writing, its baselines lost (it restarted or released).  *)
(* Messages of the old roles are dropped.                                  *)
SwapRoles ==
  /\ Swap /\ swapped < 2 /\ swapped' = swapped + 1
  /\ ws' = IF SwapNew /\ rs = "both" THEN "new" ELSE rs
  /\ rs' = ws /\ msgs' = {} /\ base' = {}
  /\ landed' = {} /\ aliveR' = FALSE /\ silentP' = FALSE /\ fresh' = FALSE /\ roundSt' = ws'

Next == Round \/ Pass \/ Propose \/ RConfirm \/ WNew \/ RNew
        \/ Lose \/ RRestart \/ SwapRoles

Spec == Init /\ [][Next]_vars

(* Never: R's pass, made after W's round, reads W silent while that round *)
(* kept W alive.                                                          *)
NeverAliveAndSilent == ~(fresh /\ aliveR /\ silentP)
(* The writer's target (S6): both sets in full while a change interrupted *)
(* by a change of owner is unfinished, at most ten drives; otherwise its  *)
(* one set, at most five.                                                  *)
WriteCap == IF ws = "both" THEN WSet(ws) = S0 \cup S1 /\ Cardinality(WSet(ws)) <= 10
            ELSE Cardinality(WSet(ws)) <= 5
=============================================================================
