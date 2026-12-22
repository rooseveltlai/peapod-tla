---- MODULE MC_w1 ----
EXTENDS SharedDisk
(* Witnesses: the live fault struck at this stage of B's takeover, and B  *)
(* serves p1 anyway.                                                       *)
NoClaimedSuccess == ~("p1" \in addr["b"] /\ stage2 = "claimed")
NoImportedSuccess == ~("p1" \in addr["b"] /\ stage2 = "imported")
====
