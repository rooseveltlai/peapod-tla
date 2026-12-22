------------------------------- MODULE Resume -------------------------------
(***************************************************************************)
(* A start with both networks down (protocol 10.8; the user's decision of *)
(* 2026-12-13; fifteenth review V2, sixteenth B2).                        *)
(*                                                                         *)
(* Two heads, one pool on the drives E, no network. Each drive holds one   *)
(* reservation key (holder and generation, or none after a reset) and one *)
(* block per head. A block carries its author's current claim (the        *)
(* generation and its attempt's state: open, confirmed or not opened) and  *)
(* the newest completed-owner record the author knows.                     *)
(*                                                                         *)
(* A take: read a strict majority; claim the next generation and write it  *)
(* drive by drive; once on half the drives, preempt drive by drive (a     *)
(* peer key at or above the claim ends the attempt); import once every    *)
(* drive holds the taker's key; write the confirmed outcome drive by      *)
(* drive; once on half, the completed-owner record is the taker's, and    *)
(* every later block of either head carries the newest record it read.    *)
(*                                                                         *)
(* An ordinary take needs the peer silent (down or stalled): the server   *)
(* heartbeat's absence and the pool rules are checked elsewhere           *)
(* (ServerBeat, SharedDisk), so here it is an oracle. A take by resume    *)
(* needs the peer present (up, not stalled) and the drives to name this   *)
(* head: the newest completed-owner record read is its own, no newer      *)
(* claim open or confirmed is read, and no peer key newer than the record *)
(* is read (the head's own older openings it knows from its journal). The *)
(* address of an ordinary take waits for the peer's to fall               *)
(* (the deadline, abstracted); a resume does not wait.                     *)
(*                                                                         *)
(* Faults: a head crashes (journal kept) and restarts; a head stalls (it   *)
(* keeps its pool and address but writes and reads nothing), recovers or  *)
(* is reset by its watchdog; the enclosure resets (every key gone, a      *)
(* serving head's pool suspended until every drive holds its key again,   *)
(* reasserted only where the peer's block shows no newer claim); a path   *)
(* to a drive is cut or healed.                                            *)
(*                                                                         *)
(* Mutants: ResumeOnClaim (resume by the newest claim read, completed or  *)
(* not: the rule before V2); IgnoreKeys (no peer-key check at resume);    *)
(* NoOpenHold (a newer open or confirmed claim does not hold a resume);   *)
(* RecEarly (the record is set at the outcome's first write, not on half: *)
(* B2); NoClaimBC (preempt before the claim is on half the drives);      *)
(* NoSecondSweep (no fresh majority read before the first preempt: 10.8, *)
(* the fifteenth review's V1 and the sixteenth's B1).                     *)
(*                                                                         *)
(* A key change while holding (8.1, fourteenth review U4): a serving      *)
(* owner whose generation changes (a merge, a re-reservation; here any   *)
(* moment) records old and new on its boot disk, writes its claim at the *)
(* new generation on every member it reaches and on half the drives,     *)
(* and only then changes its keys, drive by drive; it counts a key at    *)
(* either generation as its own until every drive carries the new one.   *)
(* Mutant RekeyFirst: keys change before the claim is written.           *)
(*                                                                         *)
(* The second sweep: before its first preempt, a take reads a strict      *)
(* majority again. Any peer claim at or above its own ends it. An        *)
(* ordinary take also ends on any change of the peer's block since it    *)
(* began (a sign of life); a resume checks its evidence again.            *)
(***************************************************************************)
EXTENDS Naturals, FiniteSets

CONSTANTS E, MaxGen, MaxFaults,
          ResumeOnClaim, IgnoreKeys, NoOpenHold, RecEarly, NoClaimBC, NoSecondSweep,
          Rekey, RekeyFirst

Heads == {"a", "b"}
None == "none"
Peer(h) == IF h = "a" THEN "b" ELSE "a"
Half(X) == 2 * Cardinality(X) >= Cardinality(E)
Maj(X) == 2 * Cardinality(X) > Cardinality(E)
MaxOf(S) == CHOOSE m \in S : \A n \in S : n <= m

(* Records and claims are ordered by generation, ties by node (b above a). *)
Newer(r, q) == r.g > q.g \/ (r.g = q.g /\ r.o = "b" /\ q.o = "a")
Newest(S) == CHOOSE r \in S : \A q \in S : ~Newer(q, r)

VARIABLES
  key,     \* [E -> [h, g]]: the reservation on each drive
  blk,     \* [E -> [Heads -> [c, op, rec]]]: each head's block on each drive
  up, stall,
  ph,      \* "idle", "claim", "fence", "serve"
  kind,    \* "ord" or "res": how the current attempt began
  g,       \* the generation of the head's current or last claim
  cop,     \* the state its block publishes: "none", "claim" (a bare claim, no opening;
           \* review 17, C16), "open", "conf", "nop"
  jrec,    \* the newest completed-owner record the head knows (journal)
  wrote,   \* drives the current broadcast (claim or outcome) reached
  snap,    \* [E -> block]: the peer's blocks when the current attempt began
  susp,    \* the head's pool is suspended (after a reset)
  addr, reach, faults,
  og,      \* ghost: the generation of the newest import (the current owner's)
  tkn,     \* ghost: the peer preempted this head's key while it served
  bad,     \* ghost: a resume preempted the present, serving current owner
  pg,      \* during a key change: the previous generation (0 when none)
  rk,      \* the key change's step: "none", "claim", "key"
  rkd      \* ghost: a key change completed

vars == <<key, blk, up, stall, ph, kind, g, cop, jrec, wrote, snap, susp, addr, reach, faults, og, tkn, bad, pg, rk, rkd>>
RK == <<pg, rk, rkd>>

R0 == [g |-> 1, o |-> "a"]
Init ==
  /\ key = [d \in E |-> [h |-> "a", g |-> 1]]
  /\ blk = [d \in E |-> [x \in Heads |->
             IF x = "a" THEN [c |-> 1, op |-> "conf", rec |-> R0]
                        ELSE [c |-> 0, op |-> "none", rec |-> R0]]]
  /\ up = [x \in Heads |-> TRUE] /\ stall = [x \in Heads |-> FALSE]
  /\ ph = [x \in Heads |-> IF x = "a" THEN "serve" ELSE "idle"]
  /\ kind = [x \in Heads |-> "ord"]
  /\ g = [x \in Heads |-> IF x = "a" THEN 1 ELSE 0]
  /\ cop = [x \in Heads |-> IF x = "a" THEN "conf" ELSE "none"]
  /\ jrec = [x \in Heads |-> R0]
  /\ wrote = [x \in Heads |-> {}]
  /\ snap = [x \in Heads |-> [d \in E |-> blk[d][Peer(x)]]]
  /\ susp = [x \in Heads |-> FALSE]
  /\ addr = [x \in Heads |-> x = "a"]
  /\ reach = [x \in Heads |-> E]
  /\ faults = 0 /\ og = 1 /\ tkn = [x \in Heads |-> FALSE] /\ bad = FALSE
  /\ pg = [x \in Heads |-> 0] /\ rk = [x \in Heads |-> "none"] /\ rkd = FALSE

Live(h) == up[h] /\ ~stall[h]
MyBlk(h) == [c |-> g[h], op |-> cop[h], rec |-> jrec[h]]
Mine(h, d) == key[d].h = h /\ (key[d].g = g[h] \/ (pg[h] > 0 /\ key[d].g = pg[h]))

(* A rotation write with a read: h writes its block on d and adopts the    *)
(* newest record found there.                                               *)
Beat(h, d) ==
  /\ Live(h) /\ d \in reach[h]
  /\ LET nr == Newest({jrec[h], blk[d]["a"].rec, blk[d]["b"].rec}) IN
       /\ jrec' = [jrec EXCEPT ![h] = nr]
       /\ blk' = [blk EXCEPT ![d][h] = [c |-> g[h], op |-> cop[h], rec |-> nr]]
  /\ blk # blk' \/ jrec # jrec'
  /\ UNCHANGED <<key, up, stall, ph, kind, g, cop, wrote, snap, susp, addr, reach, faults, og, tkn, bad, pg, rk, rkd>>

ReadRecs(h) == {jrec[h]} \cup {blk[d][x].rec : d \in reach[h], x \in Heads}
Gens(h) == {g[h]} \cup {blk[d][x].c : d \in reach[h], x \in Heads}
           \cup {key[d].g : d \in reach[h]} \cup {r.g : r \in ReadRecs(h)}
(* The newest claim read (any state but none), by generation then node.    *)
Claims(h) == {[g |-> blk[d][x].c, o |-> x] : d \in reach[h], x \in Heads}
Resumable(h) ==
  LET best == Newest(ReadRecs(h)) IN
  /\ IF ResumeOnClaim THEN Newest(Claims(h)).o = h ELSE best.o = h
  /\ IgnoreKeys \/ \A d \in reach[h] : ~(key[d].h = Peer(h) /\ key[d].g > best.g)
  /\ NoOpenHold \/ ResumeOnClaim
     \/ \A d \in reach[h] : LET pb == blk[d][Peer(h)] IN
          ~(pb.c > best.g /\ pb.op \in {"open", "conf"})

(* Timing, stated as an assumption: a head starts in minutes (it reads   *)
(* two rotations before it takes anything, 10.8), while a serving head   *)
(* whose key is gone notices within its 10-second check (9.2) and stops; *)
(* so a resume never begins while a live peer still serves on keys it no *)
(* longer holds.                                                           *)
Fenced(x) == ph[x] = "serve" /\ (tkn[x] \/ \E d \in reach[x] : key[d].h = Peer(x) /\ key[d].g >= g[x])
Begin(h, k) ==
  /\ Live(h) /\ ph[h] = "idle" /\ Maj(reach[h])
  /\ IF k = "ord" THEN ~Live(Peer(h)) ELSE Live(Peer(h)) /\ Resumable(h) /\ ~Fenced(Peer(h))
  /\ LET n == MaxOf(Gens(h)) + 1 IN
       /\ n <= MaxGen
       /\ g' = [g EXCEPT ![h] = n]
  /\ ph' = [ph EXCEPT ![h] = "claim"] /\ kind' = [kind EXCEPT ![h] = k]
  /\ cop' = [cop EXCEPT ![h] = "claim"] /\ wrote' = [wrote EXCEPT ![h] = {}]
  /\ jrec' = [jrec EXCEPT ![h] = Newest(ReadRecs(h))]
  /\ snap' = [snap EXCEPT ![h] = [d \in E |-> blk[d][Peer(h)]]]
  /\ pg' = [pg EXCEPT ![h] = 0] /\ rk' = [rk EXCEPT ![h] = "none"]
  /\ UNCHANGED <<key, blk, up, stall, susp, addr, reach, faults, og, tkn, bad, rkd>>

(* The claim, drive by drive.                                              *)
WriteClaim(h, d) ==
  /\ Live(h) /\ ph[h] \in {"claim", "fence"} /\ d \in reach[h] \ wrote[h]
  /\ blk' = [blk EXCEPT ![d][h] = MyBlk(h)]
  /\ wrote' = [wrote EXCEPT ![h] = @ \cup {d}]
  /\ UNCHANGED <<snap, key, up, stall, ph, kind, g, cop, jrec, susp, addr, reach, faults, og, tkn, bad, pg, rk, rkd>>

(* Ends an attempt that touched nothing it can import: "not opened".       *)
GiveUp(h) ==
  /\ ph' = [ph EXCEPT ![h] = "idle"] /\ cop' = [cop EXCEPT ![h] = "nop"]
  /\ UNCHANGED <<key, blk, up, stall, kind, g, jrec, wrote, snap, susp, addr, reach, faults, og, tkn, bad, pg, rk, rkd>>

SweepFails(h) ==
  \/ \E e \in reach[h] : blk[e][Peer(h)].c >= g[h]
  \/ kind[h] = "ord" /\ \E e \in reach[h] : blk[e][Peer(h)] # snap[h][e]
  \/ kind[h] = "res" /\ ~Resumable(h)
Preempt(h, d) ==
  /\ Live(h) /\ ph[h] \in {"claim", "fence"} /\ d \in reach[h] /\ ~Mine(h, d)
  /\ NoClaimBC \/ Half(wrote[h])
  /\ ph[h] = "claim" /\ ~NoSecondSweep => Maj(reach[h])
  /\ IF \/ key[d].h = Peer(h) /\ key[d].g >= g[h]
        (* 11.2 step 3: a drive with no reservation is judged by its blocks. *)
        \/ key[d].h = None /\ blk[d][Peer(h)].c >= g[h]
        \/ ph[h] = "claim" /\ ~NoSecondSweep /\ SweepFails(h)
       THEN GiveUp(h)
       ELSE /\ key' = [key EXCEPT ![d] = [h |-> h, g |-> g[h]]]
            /\ ph' = [ph EXCEPT ![h] = "fence"]
            (* The opening is recorded before the import is submitted; the  *)
            (* model marks it at the first preempt, earlier, so it holds     *)
            (* longer (review 17, C16: a bare claim is not an opening).     *)
            /\ cop' = [cop EXCEPT ![h] = "open"]
            /\ tkn' = IF key[d].h = Peer(h) /\ ph[Peer(h)] = "serve"
                       THEN [tkn EXCEPT ![Peer(h)] = TRUE] ELSE tkn
            /\ bad' = (bad \/ (kind[h] = "res" /\ key[d].h = Peer(h)
                               /\ Live(Peer(h)) /\ ph[Peer(h)] = "serve"
                               /\ g[Peer(h)] = og))
            /\ UNCHANGED <<blk, up, stall, kind, g, jrec, wrote, snap, susp, addr, reach, faults, og, pg, rk, rkd>>

(* The evidence is checked once more before the import (10.8, 11.2 step   *)
(* 2a): a peer claim at or above the attempt's read now ends it.          *)
Import(h) ==
  /\ Live(h) /\ ph[h] = "fence"
  (* Every member: a degraded import after a silence waits for the old   *)
  (* head's deadline (38, amended 2026-12-09), which this model has no   *)
  (* time for; SharedDisk checks it (review 17, C16).                    *)
  /\ \A d \in E : Mine(h, d)
  (* The opening record is on every member it holds, so on half the      *)
  (* enclosure too, before the import is asked for (11.2 step 2a, 10.8);  *)
  (* written by Beat.                                                     *)
  /\ \A d \in E : blk[d][h].c = g[h] /\ blk[d][h].op = "open"
  /\ \A d \in reach[h] : blk[d][Peer(h)].c < g[h]
  /\ ph' = [ph EXCEPT ![h] = "serve"] /\ cop' = [cop EXCEPT ![h] = "conf"]
  /\ wrote' = [wrote EXCEPT ![h] = {}] /\ susp' = [susp EXCEPT ![h] = FALSE]
  /\ jrec' = IF RecEarly THEN [jrec EXCEPT ![h] = [g |-> g[h], o |-> h]] ELSE jrec
  /\ og' = g[h] /\ tkn' = [tkn EXCEPT ![h] = FALSE]
  /\ UNCHANGED <<snap, key, blk, up, stall, kind, g, reach, faults, addr, bad, pg, rk, rkd>>

(* The confirmed outcome, drive by drive; once on half, the record.        *)
WriteOutcome(h, d) ==
  /\ Live(h) /\ ph[h] = "serve" /\ cop[h] = "conf" /\ d \in reach[h] \ wrote[h]
  /\ rk[h] = "none"
  /\ jrec[h] # [g |-> g[h], o |-> h] \/ RecEarly
  /\ LET w == wrote[h] \cup {d}
         nr == IF Half(w) THEN [g |-> g[h], o |-> h] ELSE jrec[h] IN
       /\ wrote' = [wrote EXCEPT ![h] = w]
       /\ jrec' = [jrec EXCEPT ![h] = nr]
       /\ blk' = [blk EXCEPT ![d][h] = [c |-> g[h], op |-> "conf", rec |-> nr]]
  /\ UNCHANGED <<snap, key, up, stall, ph, kind, g, cop, susp, addr, reach, faults, og, tkn, bad, pg, rk, rkd>>

(* The address follows a fresh read of the head's keys (9.1, 11.2 step 7). *)
Raise(h) ==
  /\ Live(h) /\ ph[h] = "serve" /\ ~susp[h] /\ ~addr[h]
  /\ reach[h] # {} /\ \A d \in reach[h] : Mine(h, d)
  (* Only after the confirmed outcome is on half the enclosure (11.2;     *)
  (* review 17, C16).                                                    *)
  /\ jrec[h] = [g |-> g[h], o |-> h]
  /\ kind[h] = "res" \/ ~addr[Peer(h)]
  /\ addr' = [addr EXCEPT ![h] = TRUE]
  /\ UNCHANGED <<key, blk, up, stall, ph, kind, g, cop, jrec, wrote, snap, susp, reach, faults, og, tkn, bad, pg, rk, rkd>>

(* 9.3: a serving head that reads a peer key at or above its own          *)
(* generation on a drive it reaches stops; an older peer key it preempts  *)
(* again (Reassert).                                                        *)
KeyGone(h) ==
  /\ Live(h) /\ ph[h] = "serve"
  /\ \E d \in reach[h] : key[d].h = Peer(h) /\ key[d].g >= g[h]
  /\ ph' = [ph EXCEPT ![h] = "idle"] /\ addr' = [addr EXCEPT ![h] = FALSE]
  /\ susp' = [susp EXCEPT ![h] = FALSE]
  /\ UNCHANGED <<key, blk, up, stall, kind, g, cop, jrec, wrote, snap, reach, faults, og, tkn, bad, pg, rk, rkd>>

(* 8.6: after a reset the holder reasserts where the peer's block shows   *)
(* no newer claim, and stops where it does; it clears once all are its own.*)
(* During a key change a reasserted key names the generation the drive's *)
(* own claim of this head carries: the previous one until the new claim   *)
(* is on that drive (8.1: a drive missed by the change, back after a      *)
(* reset, is reasserted at the old generation, then changed as a          *)
(* returning member, claim first). Mutant RekeyFirst: the new one.        *)
KG(h, d) == IF rk[h] # "none" /\ ~RekeyFirst /\ (rk[h] = "claim" \/ blk[d][h].c < g[h])
            THEN pg[h] ELSE g[h]
Reassert(h, d) ==
  /\ Live(h) /\ ph[h] = "serve" /\ d \in reach[h]
  /\ \/ key[d].h = None /\ susp[h]
     \/ key[d].h = Peer(h) /\ key[d].g < KG(h, d)
  /\ IF blk[d][Peer(h)].c > KG(h, d) \/ (blk[d][Peer(h)].c = KG(h, d) /\ Peer(h) = "b")
       THEN /\ ph' = [ph EXCEPT ![h] = "idle"] /\ addr' = [addr EXCEPT ![h] = FALSE]
            /\ susp' = [susp EXCEPT ![h] = FALSE]
            /\ UNCHANGED key
       ELSE /\ key' = [key EXCEPT ![d] = [h |-> h, g |-> KG(h, d)]]
            /\ UNCHANGED <<ph, addr, susp, pg, rk, rkd>>
  /\ UNCHANGED <<blk, up, stall, kind, g, cop, jrec, wrote, snap, reach, faults, og, tkn, bad, pg, rk, rkd>>
ClearPool(h) ==
  /\ Live(h) /\ ph[h] = "serve" /\ susp[h] /\ \A d \in E : Mine(h, d)
  /\ susp' = [susp EXCEPT ![h] = FALSE]
  /\ UNCHANGED <<key, blk, up, stall, ph, kind, g, cop, jrec, wrote, snap, addr, reach, faults, og, tkn, bad, pg, rk, rkd>>

(* ---- A key change while holding (8.1, U4) ---- *)
RekeyBegin(h) ==
  /\ Rekey /\ Live(h) /\ ph[h] = "serve" /\ ~susp[h] /\ rk[h] = "none"
  /\ g[h] = og /\ ~tkn[h] /\ jrec[h] = [g |-> g[h], o |-> h]
  /\ \A d \in reach[h] : Mine(h, d)
  /\ LET n == MaxOf(Gens(h)) + 1 IN
       /\ n <= MaxGen
       /\ g' = [g EXCEPT ![h] = n] /\ og' = n
  /\ pg' = [pg EXCEPT ![h] = g[h]] /\ rk' = [rk EXCEPT ![h] = "claim"]
  /\ wrote' = [wrote EXCEPT ![h] = {}]
  /\ UNCHANGED <<key, blk, up, stall, ph, kind, cop, jrec, snap, susp, addr, reach, faults, tkn, bad, rkd>>
(* The claim at the new generation, confirmed (the pool is imported);     *)
(* on half the drives it is also the completed-owner record.             *)
RekeyClaim(h, d) ==
  /\ Live(h) /\ ph[h] = "serve" /\ rk[h] # "none" /\ d \in reach[h] \ wrote[h]
  /\ LET w == wrote[h] \cup {d}
         nr == IF Half(w) THEN [g |-> g[h], o |-> h] ELSE jrec[h] IN
       /\ wrote' = [wrote EXCEPT ![h] = w]
       /\ jrec' = [jrec EXCEPT ![h] = nr]
       /\ blk' = [blk EXCEPT ![d][h] = [c |-> g[h], op |-> "conf", rec |-> nr]]
  /\ UNCHANGED <<key, up, stall, ph, kind, g, cop, snap, susp, addr, reach, faults, og, tkn, bad, pg, rk, rkd>>
(* REGISTER AND IGNORE EXISTING KEY on one drive: needs its own key there *)
(* (the reservation stays held: a lab check).                             *)
RekeyKey(h, d) ==
  /\ Live(h) /\ ph[h] = "serve" /\ rk[h] # "none" /\ d \in reach[h]
  /\ key[d] = [h |-> h, g |-> pg[h]]
  /\ RekeyFirst \/ (Half(wrote[h]) /\ reach[h] \subseteq wrote[h])
  /\ key' = [key EXCEPT ![d] = [h |-> h, g |-> g[h]]]
  /\ rk' = [rk EXCEPT ![h] = "key"]
  /\ UNCHANGED <<blk, up, stall, ph, kind, g, cop, jrec, wrote, snap, susp, addr, reach, faults, og, tkn, bad, pg, rkd>>
RekeyDone(h) ==
  /\ Live(h) /\ rk[h] = "key" /\ \A d \in E : key[d] = [h |-> h, g |-> g[h]]
  /\ rk' = [rk EXCEPT ![h] = "none"] /\ pg' = [pg EXCEPT ![h] = 0] /\ rkd' = TRUE
  /\ UNCHANGED <<key, blk, up, stall, ph, kind, g, cop, jrec, wrote, snap, susp, addr, reach, faults, og, tkn, bad>>

Fault == faults < MaxFaults /\ faults' = faults + 1
Down(h) ==
  /\ up' = [up EXCEPT ![h] = FALSE] /\ stall' = [stall EXCEPT ![h] = FALSE]
  /\ ph' = [ph EXCEPT ![h] = "idle"] /\ addr' = [addr EXCEPT ![h] = FALSE]
  /\ susp' = [susp EXCEPT ![h] = FALSE]
Crash(h) == up[h] /\ Fault /\ Down(h)
  /\ UNCHANGED <<key, blk, kind, g, cop, jrec, wrote, snap, reach, og, tkn, bad, pg, rk, rkd>>
(* A restart: an attempt that never imported is known, from the journal,   *)
(* never to have opened.                                                    *)
Restart(h) == ~up[h] /\ up' = [up EXCEPT ![h] = TRUE]
  /\ cop' = [cop EXCEPT ![h] = IF @ \in {"claim", "open"} THEN "nop" ELSE @]
  /\ UNCHANGED <<key, blk, stall, ph, kind, g, jrec, wrote, snap, susp, addr, reach, faults, og, tkn, bad, pg, rk, rkd>>
Stall(h) == Live(h) /\ Fault /\ stall' = [stall EXCEPT ![h] = TRUE]
  /\ UNCHANGED <<key, blk, up, ph, kind, g, cop, jrec, wrote, snap, susp, addr, reach, og, tkn, bad, pg, rk, rkd>>
Recover(h) == up[h] /\ stall[h] /\ stall' = [stall EXCEPT ![h] = FALSE]
  /\ UNCHANGED <<key, blk, up, ph, kind, g, cop, jrec, wrote, snap, susp, addr, reach, faults, og, tkn, bad, pg, rk, rkd>>
Watchdog(h) == up[h] /\ stall[h] /\ Down(h)
  /\ UNCHANGED <<key, blk, kind, g, cop, jrec, wrote, snap, reach, faults, og, tkn, bad, pg, rk, rkd>>
EnclReset == Fault
  /\ key' = [d \in E |-> [h |-> None, g |-> 0]]
  /\ susp' = [x \in Heads |-> ph[x] = "serve" \/ susp[x]]
  /\ UNCHANGED <<blk, up, stall, ph, kind, g, cop, jrec, wrote, snap, addr, reach, og, tkn, bad, pg, rk, rkd>>
PathCut(h, d) == d \in reach[h] /\ Fault /\ reach' = [reach EXCEPT ![h] = @ \ {d}]
  /\ UNCHANGED <<key, blk, up, stall, ph, kind, g, cop, jrec, wrote, snap, susp, addr, og, tkn, bad, pg, rk, rkd>>
PathHeal(h, d) == d \notin reach[h] /\ reach' = [reach EXCEPT ![h] = @ \cup {d}]
  /\ UNCHANGED <<key, blk, up, stall, ph, kind, g, cop, jrec, wrote, snap, susp, addr, faults, og, tkn, bad, pg, rk, rkd>>

Next ==
  \/ \E h \in Heads :
       \/ Begin(h, "ord") \/ Begin(h, "res") \/ Import(h) \/ Raise(h) \/ KeyGone(h)
       \/ RekeyBegin(h) \/ RekeyDone(h)
       \/ ClearPool(h) \/ Crash(h) \/ Restart(h) \/ Stall(h) \/ Recover(h) \/ Watchdog(h)
       \/ \E d \in E : Beat(h, d) \/ WriteClaim(h, d) \/ Preempt(h, d)
                       \/ WriteOutcome(h, d) \/ Reassert(h, d)
                       \/ RekeyClaim(h, d) \/ RekeyKey(h, d) \/ PathCut(h, d) \/ PathHeal(h, d)
  \/ EnclReset

Spec == Init /\ [][Next]_vars

(* Two heads write the pool: each, serving and not suspended, holds a key. *)
Writes(h) == up[h] /\ ph[h] = "serve" /\ ~susp[h] /\ \E d \in E : Mine(h, d)
NoTwoWriters == ~(Writes("a") /\ Writes("b"))
NoTwoAddr == ~(addr["a"] /\ addr["b"])
(* A resume never fences a present peer that is serving the pool.          *)
NoFenceLive == ~bad
(* Witness, expected violated: a resume completed.                         *)
NoResume == ~\E h \in Heads : kind[h] = "res" /\ ph[h] = "serve" /\ addr[h]
(* Witness, expected violated: an ordinary takeover by b completes.       *)
NoTakeover == ~(kind["b"] = "ord" /\ ph["b"] = "serve")
(* Witness, expected violated: a key change completed.                    *)
NoRekey == ~rkd
(* The rule's aim (8.1): a key a key change wrote names no generation    *)
(* newer than its holder's claim on that drive. Not a safety goal: a     *)
(* check that the order is what the model does. (A take may preempt a    *)
(* drive before its claim reaches it, once on half: more permissive than  *)
(* the rule, so takes are left out of this check.)                        *)
KeyCarried == \A d \in E : (key[d].h \in Heads /\ rk[key[d].h] # "none" /\ key[d].g = g[key[d].h])
                            => blk[d][key[d].h].c >= key[d].g
=============================================================================
