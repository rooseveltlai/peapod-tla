---------------------------- MODULE MC_latemiss ----------------------------
(***************************************************************************)
(* The late-miss schedule (review of 2026-12-09, G1), searched in full.    *)
(* A guide prunes what the schedule does not need, so that a breadth-first *)
(* search reaches it: no person's move (no release), only head a hangs,    *)
(* only head b loses a path, and only to one member of p1. Within that,     *)
(* every schedule is explored. MC_shared_latemiss.cfg (mutant) must fail;  *)
(* MC_shared_hangpath.cfg (the fix) must pass. A pass shows the fix within  *)
(* the guide only; the full configurations cover the rest.                  *)
(***************************************************************************)
EXTENDS SharedDisk

Guide ==
  /\ \A h \in Heads, p \in Pools : ~rec[h][p].rel
  /\ ~hung["b"]
  /\ path["a"] = Drives \ StartDead
  /\ Drives \ path["b"] \subseteq P1
  /\ Cardinality(Drives \ path["b"]) <= 1
=============================================================================
