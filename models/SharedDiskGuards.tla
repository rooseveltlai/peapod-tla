---------------------------- MODULE SharedDiskGuards ----------------------------
(* TLC only: checks that each guard in SharedDisk equals ENABLED of its    *)
(* action. Kept apart because Apalache has no ENABLED. Check it with a    *)
(* copy of MC_shared_claims.cfg naming this module and adding             *)
(* INVARIANT GuardsExact.                                                  *)
EXTENDS SharedDisk

(* The guards are what ENABLED would compute (each action's effects are   *)
(* plain assignments); checked by GuardsExact, and needed because an     *)
(* inductive-invariant checker (Apalache) has no ENABLED (2026-12-09).    *)
GuardsExact ==
  \A h \in Heads, p \in Pools :
    /\ (ENABLED Import(h, p)) <=> ImportG(h, p)
    /\ (ENABLED ImportDone(h, p)) <=> ImportDoneG(h, p)
    /\ (ENABLED Clear(h, p)) <=> ClearG(h, p)
    /\ (ENABLED Resume(h, p)) <=> ResumeG(h, p)
    /\ (ENABLED Raise(h, p)) <=> RaiseG(h, p)
    /\ (ENABLED ClaimSilent(h, p)) <=> ClaimSilentG(h, p)
    /\ \A d \in Mem(p) : /\ (ENABLED Reg(h, p, d)) <=> RegG(h, p, d)
                         /\ (ENABLED Pre(h, p, d)) <=> PreG(h, p, d)

=============================================================================
