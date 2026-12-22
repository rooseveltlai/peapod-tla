---------------------------- MODULE MC_split ----------------------------
(***************************************************************************)
(* The split of review 5 (2026-12-12, L1), searched in full within a      *)
(* guide. p1 is a mirror of d1 (x) and d2 (y); y starts absent for both    *)
(* heads, so both hold the list {x}, b having acknowledged it. The        *)
(* networks fail before any heartbeat and stay down. Head a may heal y    *)
(* and lose x, stop, be reset by its watchdog and restart; head b runs     *)
(* throughout and never reaches y. No person's move, no hang, no shelf    *)
(* fault. The rule of 2026-12-12 must pass. A restarted a, preempting y,  *)
(* must still land on x, its kept list, to be alive and import; so mutant *)
(* OwnList, which weakens only the taker, cannot fail here. A pass shows   *)
(* the rule within the guide only.                                          *)
(***************************************************************************)
EXTENDS SharedDisk

X == CHOOSE d \in P1 : d \notin StartDead   \* x, the leg both reach at the start
Guide ==
  /\ net => \A h \in Heads : ~beat[h] /\ ~scanned[h]
  /\ \A h \in Heads, p \in Pools : ~rec[h][p].rel
  /\ \A h \in Heads : ~hung[h]
  /\ up["b"]
  /\ path["b"] \subseteq {X}
  /\ encl
=============================================================================
