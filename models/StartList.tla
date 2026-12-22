----------------------------- MODULE StartList -----------------------------
(* Protocol 18.6 and 8.6 (the user's decisions, 2026-12-18; revised after *)
(* review 17, C2, C3, C4 and C6): a head whose boot disk cannot be written *)
(* keeps reporting its newest-data lists, unrecorded; an agent that starts *)
(* with an unwritable boot disk stays silent; every start takes the newest *)
(* list among its boot copy, its own blocks on the drives and what the     *)
(* peer holds from it, and reports it again as its floor list. This model  *)
(* checks those rules for one pool, the holder A and the peer B.           *)
(*                                                                         *)
(* A list is (e, n, id, r): the start that made it and a counter within   *)
(* that start (its version, 10.7: compared as one number, start number    *)
(* first), a fresh identity standing for its contents, and the run that  *)
(* made it, a ghost independent of the version (review 17, C6), so the    *)
(* properties do not trust the numbering they check. The start number is *)
(* the larger of the clock and one above the last start time recorded on  *)
(* the boot disk, recorded before the first block (8.6); with every start *)
(* on a writable boot disk it is one above the record (bootE).            *)
(*                                                                         *)
(* Two dangers:                                                            *)
(*  - data: A serves the pool from a list older than one of an earlier run *)
(*    read back on half the drives (the strict newest-data rule; a list on *)
(*    fewer than half the drives and never recorded is section 7's        *)
(*    accepted gap);                                                       *)
(*  - landing: A serves while B holds a list of A's that A does not owe,  *)
(*    so A's disk heartbeat may miss the drives B watches (two writers),  *)
(*    unless A's floor, a list of its current start number on half the     *)
(*    drives, is newer: B can take only after a strict-majority read,     *)
(*    which meets it.                                                      *)
(*                                                                         *)
(* A owes (10.7) every list it reported (made current: sent and written  *)
(* in its blocks) from the newest B acknowledged on:                     *)
(* kept in memory (obl) and on the boot disk (bootK) when it can write it. *)
(* Two kinds of restart: a crash or host boot (service ends) and an agent *)
(* restart over the imported pool (service goes on, 10.8), each a start.  *)
(* When the boot disk works again the agent learns it by recording its    *)
(* current list and obligations: one step (BootFix).                      *)
(* Left out: list contents beyond identity, sets and landings, a block's  *)
(* two copies (SharedDisk), B's own paths (B is taken to reach every live *)
(* drive within a start's two rotations), timing.                          *)
EXTENDS Integers, FiniteSets

CONSTANTS Drives, MaxN, MaxE, MaxFaults,
          ClockBack,  \* mutant: a start reuses its last start number (the record ignored)
          NoFloor,    \* mutant: A serves without a list of its start number on half the drives
          BootOnly,   \* mutant: a start trusts its boot copy alone
          SilentOff,  \* mutant: a start with an unwritable boot disk runs (no silent start)
          NoOblRec    \* mutant: obligations are not kept on the boot disk

N == Cardinality(Drives)
Unk == [e |-> 0, n |-> 0, id |-> 0, r |-> 0]
Lt(a, b) == a.e < b.e \/ (a.e = b.e /\ a.n < b.n)
Newest(S) == CHOOSE a \in S : \A b \in S : ~Lt(a, b)
L0 == [e |-> 1, n |-> 1, id |-> 1, r |-> 1]

VARIABLES
  up,      \* A's agent runs
  serving, \* A serves the pool
  cur,     \* A's newest list in memory; Unk: down or not established
  kn,      \* the lists A knows this run
  obl,     \* the lists A owes: sent, from the newest B acknowledged on (in memory)
  ae,      \* A's start number this run
  run,     \* ghost: A's run count
  bootBad, \* A's boot disk cannot be written
  bootE,   \* the last start number recorded on A's boot disk
  bootV,   \* the list on A's boot disk
  bootK,   \* the obligations on A's boot disk
  ids,     \* identities used
  blk,     \* A's list in its block on each drive
  dead, cut, net,
  bv,      \* the newest list of A's that B holds
  ack,     \* the newest list of A's that B has acknowledged to A
  pubs,    \* every list read back on half the drives
  base,    \* the list A established at its start: what its newest-data checks use
  flv,     \* A's floor this run: its newest list of its current start number read
           \* back on half the drives; Unk: none
  faults

vars == <<up, serving, cur, kn, obl, ae, run, bootBad, bootE, bootV, bootK, ids, blk,
          dead, cut, net, bv, ack, pubs, base, flv, faults>>

Reach == Drives \ (dead \cup cut)
FloorNow == flv # Unk

Est ==
  LET R == Reach
      own == Newest({bootV} \cup {blk[d] : d \in R})
  IN IF BootOnly THEN bootV
     ELSE IF net THEN Newest({own, bv})
     ELSE IF 2 * Cardinality(R) <= N THEN Unk
     ELSE own

(* The floor list (18.6; review 17, C3): the established list's drives    *)
(* reported again as the first list of start e, run x.                    *)
Floor(l, e, x) == [e |-> e, n |-> 1, id |-> l.id, r |-> x]

Init ==
  /\ up = TRUE /\ serving = TRUE /\ cur = L0 /\ kn = {L0} /\ obl = {L0} /\ ae = 1 /\ run = 1
  /\ bootBad = FALSE /\ bootE = 1 /\ bootV = L0 /\ bootK = {L0} /\ ids = 1
  /\ blk = [d \in Drives |-> L0]
  /\ dead = {} /\ cut = {} /\ net = TRUE /\ bv = L0 /\ ack = L0 /\ pubs = {L0}
  /\ base = L0 /\ flv = L0 /\ faults = 0

Fault == faults < MaxFaults /\ faults' = faults + 1

(* A new report: only while A has a copy (10.7).                          *)
NewList ==
  /\ up /\ serving /\ cur # Unk
  /\ (IF cur.e = ae THEN cur.n ELSE 0) < MaxN
  /\ LET l == [e |-> ae, n |-> IF cur.e = ae THEN cur.n + 1 ELSE 1, id |-> ids + 1, r |-> run] IN
     /\ cur' = l /\ kn' = kn \cup {l} /\ ids' = ids + 1
     /\ bootV' = (IF bootBad THEN bootV ELSE l)
     /\ obl' = obl \cup {l} /\ bootK' = IF bootBad THEN bootK ELSE bootK \cup {l}
  /\ UNCHANGED <<up, serving, ae, run, bootBad, bootE, blk, dead, cut, net, bv, ack, pubs, base, flv, faults>>

Write(d) ==
  /\ up /\ cur # Unk /\ d \in Reach
  /\ blk[d] # cur
  /\ LET nb == [blk EXCEPT ![d] = cur]
         half == 2 * Cardinality({x \in Drives : nb[x] = cur}) >= N IN
     /\ blk' = nb
     /\ pubs' = (IF half THEN pubs \cup {cur} ELSE pubs)
     /\ flv' = (IF cur.e = ae /\ half /\ (flv = Unk \/ Lt(flv, cur)) THEN cur ELSE flv)
  /\ UNCHANGED <<up, serving, cur, kn, obl, ae, run, bootBad, bootE, bootV, bootK, ids, dead, cut, net, bv, ack, base, faults>>

(* A sends its current list over a network.                              *)
Send ==
  /\ up /\ net /\ cur # Unk /\ Lt(bv, cur)
  /\ bv' = cur
  /\ UNCHANGED <<up, serving, cur, kn, obl, ae, run, bootBad, bootE, bootV, bootK, ids, blk, dead, cut, net, ack, pubs, base, flv, faults>>
(* B reads a block (it acknowledges only over a network, below).          *)
Read(d) ==
  /\ d \notin dead /\ Lt(bv, blk[d])
  /\ bv' = blk[d]
  /\ UNCHANGED <<up, serving, cur, kn, obl, ae, run, bootBad, bootE, bootV, bootK, ids, blk, dead, cut, net, ack, pubs, base, flv, faults>>
(* B acknowledges the list it holds; A retires what is older (the         *)
(* acknowledged one stays owed, 10.7). A retires on its boot disk only    *)
(* when it can write it.                                                  *)
Ack ==
  /\ up /\ net /\ Lt(ack, bv)
  /\ ack' = bv
  /\ obl' = {l \in obl : ~Lt(l, bv)} \cup {bv}
  /\ bootK' = IF bootBad THEN bootK ELSE {l \in bootK : ~Lt(l, bv)} \cup {bv}
  /\ UNCHANGED <<up, serving, cur, kn, ae, run, bootBad, bootE, bootV, ids, blk, dead, cut, net, bv, pubs, base, flv, faults>>

(* A gains the pool: only with a working boot disk, a known list, and     *)
(* (the floor) a list of its start number on half the drives.             *)
Serve ==
  /\ up /\ ~serving /\ ~bootBad /\ cur # Unk
  /\ NoFloor \/ FloorNow
  /\ serving' = TRUE
  /\ UNCHANGED <<up, cur, kn, obl, ae, run, bootBad, bootE, bootV, bootK, ids, blk, dead, cut, net, bv, ack, pubs, base, flv, faults>>
Stop ==
  /\ serving /\ serving' = FALSE
  /\ UNCHANGED <<up, cur, kn, obl, ae, run, bootBad, bootE, bootV, bootK, ids, blk, dead, cut, net, bv, ack, pubs, base, flv, faults>>

Crash ==
  /\ up /\ Fault
  /\ up' = FALSE /\ serving' = FALSE /\ cur' = Unk /\ kn' = {} /\ obl' = {} /\ flv' = Unk
  /\ UNCHANGED <<ae, run, bootBad, bootE, bootV, bootK, ids, blk, dead, cut, net, bv, ack, pubs, base>>

(* What a start knows of its obligations: the boot record.               *)
Owed == IF NoOblRec THEN {} ELSE bootK

(* A start (after a crash or a host boot). An agent that starts with an  *)
(* unwritable boot disk stays silent until the disk works (18.6; review   *)
(* 17, C4): so every start has a working boot disk. Mutant SilentOff: it  *)
(* starts.                                                                 *)
Start ==
  /\ ~up /\ bootE < MaxE
  /\ SilentOff \/ ~bootBad
  (* Timing (10.8, 15.2): a start reads for two rotations, B reads every    *)
  (* drive once a rotation, and with a network the two merge every second; *)
  (* so a start in contact ends only after B has read every drive it      *)
  (* reaches, and A has what B holds.                                       *)
  /\ net => \A d \in Drives \ dead : ~Lt(bv, blk[d])
  /\ up' = TRUE /\ flv' = Unk /\ run' = run + 1
  /\ IF ClockBack THEN ae' = bootE /\ UNCHANGED bootE
     ELSE ae' = bootE + 1 /\ bootE' = bootE + 1
  /\ base' = Est
  /\ IF Est = Unk THEN cur' = Unk /\ kn' = Owed /\ obl' = Owed /\ UNCHANGED <<bootV, bootK>>
     (* Its obligations are rebuilt the same way (18.6): the established  *)
     (* list, what the peer holds when a network answers, and the floor,  *)
     (* all recorded.                                                     *)
     ELSE LET r == Floor(Est, ae', run + 1)
              o == Owed \cup {Est, r} \cup (IF net THEN {bv} ELSE {}) IN
          /\ cur' = r /\ kn' = o /\ obl' = o
          /\ bootV' = (IF bootBad THEN bootV ELSE r)
          /\ bootK' = IF bootBad THEN bootK ELSE bootK \cup o
  /\ UNCHANGED <<serving, bootBad, ids, blk, dead, cut, net, bv, ack, pubs, faults>>
(* An agent restart over the imported pool (10.8): service goes on; ZFS   *)
(* gives the current drives (cur's identity), reported as the first list  *)
(* of the new start; what it owes comes from the boot record.            *)
AgentRestart ==
  /\ up /\ serving /\ cur # Unk /\ bootE < MaxE /\ Fault
  /\ SilentOff \/ ~bootBad
  /\ run' = run + 1 /\ flv' = Unk
  /\ IF ClockBack THEN ae' = bootE /\ UNCHANGED bootE
     ELSE ae' = bootE + 1 /\ bootE' = bootE + 1
  /\ LET r == Floor(cur, ae', run + 1) IN
       /\ cur' = r /\ kn' = Owed \cup {bootV, r} /\ obl' = Owed \cup {r}
       /\ bootV' = (IF bootBad THEN bootV ELSE r)
       /\ bootK' = IF bootBad THEN bootK ELSE bootK \cup {r}
  (* The copy is open: its data is what ZFS writes, the current list.     *)
  /\ base' = cur
  /\ UNCHANGED <<up, serving, bootBad, ids, blk, dead, cut, net, bv, ack, pubs>>
Learn ==
  /\ up /\ cur = Unk /\ Est # Unk
  /\ LET r == Floor(Est, ae, run)
         o == {Est, r} \cup (IF net THEN {bv} ELSE {}) IN
     /\ cur' = r /\ kn' = kn \cup o /\ obl' = obl \cup o
     /\ bootV' = (IF bootBad THEN bootV ELSE r)
     /\ bootK' = IF bootBad THEN bootK ELSE bootK \cup o
  /\ base' = Est
  /\ UNCHANGED <<up, serving, ae, run, bootBad, bootE, ids, blk, dead, cut, net, bv, ack, pubs, flv, faults>>

BootBreak == ~bootBad /\ Fault /\ bootBad' = TRUE
             /\ UNCHANGED <<up, serving, cur, kn, obl, ae, run, bootE, bootV, bootK, ids, blk, dead, cut, net, bv, ack, pubs, base, flv>>
(* The disk works again: a running agent learns it by recording its       *)
(* current list and its obligations.                                      *)
BootFix   == bootBad /\ bootBad' = FALSE
             /\ bootV' = (IF up /\ cur # Unk THEN cur ELSE bootV)
             /\ bootK' = (IF up THEN obl ELSE bootK)
             /\ UNCHANGED <<up, serving, cur, kn, obl, ae, run, bootE, ids, blk, dead, cut, net, bv, ack, pubs, base, flv, faults>>
Die(d)    == d \notin dead /\ Fault /\ dead' = dead \cup {d}
             /\ UNCHANGED <<up, serving, cur, kn, obl, ae, run, bootBad, bootE, bootV, bootK, ids, blk, cut, net, bv, ack, pubs, base, flv>>
Cut(d)    == d \notin cut /\ Fault /\ cut' = cut \cup {d}
             /\ UNCHANGED <<up, serving, cur, kn, obl, ae, run, bootBad, bootE, bootV, bootK, ids, blk, dead, net, bv, ack, pubs, base, flv>>
Heal(d)   == d \in cut /\ cut' = cut \ {d}
             /\ UNCHANGED <<up, serving, cur, kn, obl, ae, run, bootBad, bootE, bootV, bootK, ids, blk, dead, net, bv, ack, pubs, base, flv, faults>>
NetDown   == net /\ Fault /\ net' = FALSE
             /\ UNCHANGED <<up, serving, cur, kn, obl, ae, run, bootBad, bootE, bootV, bootK, ids, blk, dead, cut, bv, ack, pubs, base, flv>>
NetUp     == ~net /\ net' = TRUE
             /\ UNCHANGED <<up, serving, cur, kn, obl, ae, run, bootBad, bootE, bootV, bootK, ids, blk, dead, cut, bv, ack, pubs, base, flv, faults>>

Next ==
  \/ NewList \/ Send \/ Ack \/ Serve \/ Stop \/ Crash \/ Start \/ AgentRestart \/ Learn
  \/ BootBreak \/ BootFix \/ NetDown \/ NetUp
  \/ \E d \in Drives : Write(d) \/ Read(d) \/ Die(d) \/ Cut(d) \/ Heal(d)

Spec == Init /\ [][Next]_vars

(* Data: serving, the list A's newest-data checks used is never older     *)
(* than a list of an earlier run read back on half the drives (runs, not  *)
(* versions, say which is earlier).                                       *)
DataOK == serving => \A l \in pubs : l.r < run => ~Lt(base, l)
(* Landing: serving, A owes or knows the list B holds, or its floor is     *)
(* newer: B meets the floor before it can take and keeps its list only if  *)
(* the floor is not newer.                                                 *)
LandOK == serving => (bv \in kn \cup obl \/ (FloorNow /\ Lt(bv, flv)))

(* Witnesses, each expected violated.                                     *)
NoUnrecorded == ~(bootBad /\ Lt(bootV, bv))             \* an unrecorded list reaches B
NoGap == ~(serving /\ bv.r < run /\ Lt(base, bv) /\ bv \notin pubs)   \* section 7's gap: reached
NoServeAgain == ~(serving /\ faults > 0 /\ run > 1)     \* A serves again after a restart
NoAgentRestart == ~(serving /\ run > 1 /\ ~FloorNow)    \* serving on after an agent restart, before a floor
=============================================================================
