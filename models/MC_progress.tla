---------------------------- MODULE MC_progress ----------------------------
(***************************************************************************)
(* Progress of the shared-storage protocol, scoped (review of 2026-12-09,  *)
(* G5; protocol section 20). SharedDisk.tla checks safety only: "never two *)
(* writers" holds as well when no head ever serves. This module adds        *)
(* fairness and asks that every pool is, again and again, either served or  *)
(* in a state the protocol names as held back.                              *)
(*                                                                         *)
(* Fairness. The protocol's own steps are fair: a step that stays possible  *)
(* is taken (weak fairness), and a step that gains a pool (claim, register, *)
(* preempt, read back, import, address), which a new period can disable    *)
(* again, is taken if it is possible again and again (strong fairness).     *)
(* The world's steps are not fair: a fault, a repair (a path, a network,   *)
(* the enclosure coming back), a head starting again after a crash, a     *)
(* person's move (Move) and the answer through the drives may never        *)
(* happen. So a crashed head may stay down for ever, and the other must    *)
(* serve its pools.                                                         *)
(*                                                                         *)
(* Held back, named by the protocol, each reported with a person's way out:*)
(*   - the enclosure is off;                                               *)
(*   - no running head reaches a member of the pool;                       *)
(*   (until 2026-12-22 also a final release to a peer not running, 13.5; *)
(*     with the release gone, the giver takes the pool back by silence);  *)
(*   - the generation bound is reached (the model's own limit, not a rule) *)
(*     and the pool can go on only by a new generation: no running head    *)
(*     may serve it under its own entry, and nothing is under way (review  *)
(*     of 2026-12-11, H2: a take already claimed must still finish).        *)
(* Nothing else excuses a pool that is not served. Served means an address *)
(* on a copy that is imported, not suspended, and has a member that takes  *)
(* its writes (review of 2026-12-11, J7).                                  *)
(*                                                                         *)
(* Fairness is per kind of step, over every head, pool and drive at once: *)
(* TLC cannot take one condition per step instance (with about forty it  *)
(* reports the property a tautology). Grouping is weaker: a step of one  *)
(* head may starve another's. A failure is read from its trace for that.  *)
(* The heartbeat's two steps are fair per head: each head runs its own    *)
(* loop every period. Grouped, one head's disk beats and the other's     *)
(* scans of them took turns for ever, the first head never scanned, no   *)
(* period ended, and a suspended pool was never resumed (MC_progress_clear,*)
(* 2026-12-11: the fixed model and its mutant alike).                     *)
(*                                                                         *)
(* No SYMMETRY: TLC's liveness checking is not sound with it.              *)
(***************************************************************************)
EXTENDS SharedDisk

(* A period is long enough for the agent's reservation reads: it ends    *)
(* only once no head has a member left to read back (8.4, 12.4: the agent *)
(* reads every member it reaches each period, within the reservation-read *)
(* deadline). Without it a period could end after each single read, and a *)
(* pool that needs two members read back in one period, to resume after a *)
(* shelf blink, never had both (MC_progress_clear, 2026-12-11). Safety     *)
(* checks keep every order (SharedDisk's Spec).                           *)
(* The assumption is timely I/O: a drive a head reaches answers within  *)
(* the period; one that does not is a lost path, which the model has.    *)
ReadsDone == \A h \in Heads, d \in Drives : ~ENABLED ReadBack(h, d)
(* The settle runs' bookkeeping (ev, tcount, stage2, calm) stays put:     *)
(* progress runs have no scenario.                                       *)
Fixed == UNCHANGED <<ev, tcount, stage2, calm>>
T == Tick /\ ReadsDone /\ LostNext /\ EndNext(TRUE) /\ DispNext /\ SilNext /\ DoomNext /\ KeptNext(TRUE) /\ Fixed
A(x) == x /\ LostNext /\ EndNext(FALSE) /\ DispNext /\ SilNext /\ DoomNext /\ KeptNext(FALSE) /\ Fixed
(* A step that only voids read-backs (a preempt of a member this takeover *)
(* already took and holds alone) changes nothing on the drives; repeated, *)
(* it would keep a period from ending for ever (review of 2026-12-11, J6).*)
(* The agent sends no such command; safety checks keep it (Spec).         *)
Others == <<up, hung, net, encl, path, regs, resv, imported, pend, susp, addr, rec, blk,
            tk, tkWait, met, seenAgo, aliveAgo, unseen, guest, fcopy, beat,
            scanned, quiet, shown, moved, covered, based, took, lost, ended, miss, faults,
            rset, bbase, expd, rw, pubs, bwd, rcv, ackw, pv, wsince, cut, ep, disp, bySil, kg, doom, fresh, kept, bootBad>>
(* A read-back that finds the drive no longer its own alone is kept: it  *)
(* is a real observation, not a voided read (review of 2026-12-11, K12).  *)
Idle == /\ UNCHANGED Others /\ \A h \in Heads : rb'[h] \subseteq rb[h]
        /\ ~\E h \in Heads, d \in Drives : ReadBack(h, d)
(* A head's own reboots (a suspended pool, not alive for L: Doomed) are  *)
(* the watchdog's reset, a step of Act (C2, C4, 2026-12-21).             *)
(* An agent process restarted over a steady hold (10.5) is not a fair     *)
(* step: a dead agent may stay dead, and its watchdog resets the host.      *)
R == \E h \in Heads : AgentRestart(h) /\ LostNext /\ EndNext(FALSE) /\ DispNext /\ SilNext /\ Fixed
PNext == T \/ (A(Act) /\ ~Idle) \/ R
(* Fairness is on the same steps PNext admits: a step PNext excludes as   *)
(* idle is never required (review 5, L13).                                *)
(* The fair steps are protocol steps (ActCore): none changes bootBad.    *)
AP(x) == A(x /\ UNCHANGED bootBad) /\ ~Idle

Fairness ==
  /\ WF_vars(T)
  /\ WF_vars(AP(NetBeat))
  /\ \A h \in Heads : WF_vars(AP(DiskBeat(h)))
  /\ \A h \in Heads : WF_vars(AP(Scan(h)))
  /\ WF_vars(\E h \in Heads : AP(StopNotAlive(h)))
  /\ WF_vars(\E h \in Heads : AP(WatchdogReset(h)))
  /\ WF_vars(\E h \in Heads : AP(GuestOut(h)))
  /\ WF_vars(\E h \in Heads, d \in Drives : AP(Evict(h, d)))
  /\ WF_vars(\E h \in Heads, d \in Drives : AP(DropKey(h, d)))
  /\ SF_vars(\E h \in Heads, d \in Drives : AP(ReadBack(h, d)))
  /\ WF_vars(\E h \in Heads, p \in Pools : AP(KeyGone(h, p)))
  /\ WF_vars(\E h \in Heads, p \in Pools : AP(Export(h, p)))
  /\ WF_vars(\E h \in Heads, p \in Pools : AP(Suspend(h, p)))
  /\ WF_vars(\E h \in Heads, p \in Pools : AP(Abandon(h, p)))
  /\ WF_vars(\E h \in Heads, p \in Pools : AP(AbandonOpen(h, p)))
  /\ WF_vars(\E h \in Heads, p \in Pools : AP(Report(h, p)))
  /\ WF_vars(\E h \in Heads, p \in Pools : AP(ImportDone(h, p)))
  /\ WF_vars(\E h \in Heads, p \in Pools : AP(ImportFail(h, p)))
  /\ SF_vars(\E h \in Heads, p \in Pools : AP(WordTake(h, p)))
  /\ SF_vars(\E h \in Heads, p \in Pools : AP(ClaimSilent(h, p)))
  /\ SF_vars(\E h \in Heads, p \in Pools : AP(TakeMoved(h, p)))
  /\ SF_vars(\E h \in Heads, p \in Pools : AP(ServeOwn(h, p)))
  /\ SF_vars(\E h \in Heads, p \in Pools : AP(Import(h, p)))
  /\ SF_vars(\E h \in Heads, p \in Pools : AP(Raise(h, p)))
  /\ SF_vars(\E h \in Heads, p \in Pools : \E d \in Mem(p) : AP(Reg(h, p, d)))
  /\ SF_vars(\E h \in Heads, p \in Pools : \E d \in Mem(p) : AP(Pre(h, p, d)))
  /\ SF_vars(\E h \in Heads, p \in Pools : \E d \in Mem(p) : AP(ReReg(h, p, d)))
  /\ SF_vars(\E h \in Heads, p \in Pools : \E d \in Mem(p) : AP(ReTake(h, p, d)))
  /\ SF_vars(\E h \in Heads, p \in Pools : \E d \in Mem(p) : AP(ReclaimMissing(h, p, d)))

FairSpec == Init /\ [][PNext]_vars /\ Fairness

(* The scope: at most one move per pool, a receiver's claim from          *)
(* generation 0 (Move; review 33, AI10: per pool, not per run).           *)
(* A person's move is never required to happen, so leaving later ones out  *)
(* removes behaviours without adding any; the protocol's steps are all    *)
(* kept. It is what lets TLC finish: moves back and forth multiply the     *)
(* states (the unscoped run of MC_progress_deaddrive stopped at 94.6      *)
(* million states, the lab host's disk full, 2026-12-10).                 *)
OneMove ==
  \A h \in Heads, p \in Pools :
    (* one move per pool, from generation 0 (S1)                           *)
    (tk[h][p] = "idle" /\ tk'[h][p] = "moving") => rec[h][p].n = 0

Served(p) == \E h \in Heads : p \in addr[h] /\ p \in imported[h] /\ p \notin susp[h]
                               /\ \E d \in Mem(p) : CanWrite(h, d)
(* Only a new claim could serve p, and the                                *)
(* bound forbids it: no take, job or copy of p anywhere, and no running   *)
(* head whose own entry lets it serve p as its own: the own route needs   *)
(* the peer's answer (OwnOK), so a head alone must claim (2026-12-12: a    *)
(* head back alone at the bound was not excused, MC_progress_base).        *)
NeedsNewGen(p) ==
  \A h \in Heads :
    /\ tk[h][p] = "idle" /\ p \notin imported[h] \cup pend[h]
    /\ Agent(h) => (rec[h][p].owner # h \/ ~OwnOK(h, p))
(* Every running head is at the bound: none could claim the pool (review  *)
(* of 2026-12-11, J7: one head's claim, never published, at the bound did  *)
(* not stop its peer from claiming).                                       *)
AtBound(p) == (\A h \in Heads : Agent(h) => rec[h][p].n >= MaxGen) /\ NeedsNewGen(p)
(* A head alone (its peer down) that cannot cover the pool by route (a),  *)
(* or cannot reach the newest list it holds: the pool is held back,       *)
(* reported with the way out (10.7, 11.2 step 2a; review 6, M2). A take  *)
(* already under way, a job or a copy is not excused. Since review 7 the  *)
(* slow path of the server heartbeat (ServerBeat.tla, not in this model)  *)
(* takes where the taker holds no list from the peer; here such a pool is *)
(* held back.                                                              *)
CanCover(h, p) ==
  /\ OwnList \/ (rcv[h][p].v > 0 /\ rcv[h][p] = rw[h][p])   \* as RouteA (review 9, P3)
  /\ RouteList(h, p) \cap SetOf(p) # {}
  /\ RouteList(h, p) \cap SetOf(p) \subseteq Reached(h, p)
AloneStuck(p) ==
  \A h \in Heads : Agent(h) =>
    /\ ~up[Peer(h)] /\ tk[h][p] = "idle" /\ p \notin imported[h] \cup pend[h]
    /\ ~(CanCover(h, p) /\ Req(h, p) \subseteq Reached(h, p))
HeldBack(p) ==
  \/ AloneStuck(p)
  \/ ~encl
  \/ \A h \in Heads : ~up[h] \/ Reached(h, p) = {}
  \/ AtBound(p)

(* Every pool is served, or held back, again and again.                    *)
Progress == \A p \in Pools : []<>(Served(p) \/ HeldBack(p))
=============================================================================
