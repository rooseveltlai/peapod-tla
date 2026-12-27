------------------------------ MODULE OneWay ------------------------------
(***************************************************************************)
(* A targeted model (2026-12-26): can a network that carries one          *)
(* direction only, slow messages or drifting clocks let the idle head B   *)
(* raise a pool's address while the serving head A still has it?          *)
(*                                                                         *)
(* SharedDisk.tla treats both networks as one link that is up or down for *)
(* both heads at once, its heads keep one clock, and a message arrives in *)
(* the tick it was sent. Here, in real time (one tick, one heartbeat      *)
(* period), for one pool:                                                  *)
(*   - each direction is its own link (A to B, B to A), cut and restored  *)
(*     separately; the two networks are merged per direction, since a     *)
(*     heartbeat on one may be answered on the other (10.1);              *)
(*   - a message takes one tick or more, at most Dm + 1; a link cut loses *)
(*     what is in flight;                                                  *)
(*   - each head's monotonic clock advances 0, 1 or 2 a tick, at most Dr  *)
(*     ticks away from real time;                                          *)
(*   - A's disk heartbeat lands in the tick it is written, and B reads it *)
(*     in that tick (its earliest sight of A); a cut path stalls A's      *)
(*     writes (ZFS has not suspended the pool yet, the worst case) or     *)
(*     fails B's reads.                                                    *)
(* The rules modelled:                                                     *)
(*   - 10.1: each heartbeat names the newest of the peer's it received;   *)
(*     receiving one is a sign of life;                                    *)
(*   - 10.5: A is alive while, within the last L by its own clock, a disk *)
(*     round landed or B answered a heartbeat A sent, counted at that     *)
(*     heartbeat's send time; once not alive, A drops its address within  *)
(*     S and stops petting for good; the watchdog resets A W ticks after  *)
(*     its last pet; a hung agent neither sends, writes, drops nor pets;  *)
(*   - 10.4: a read B cannot make is no silence (its count restarts);     *)
(*   - 11.3: B raises the address at Aw by its own clock after its last   *)
(*     sign of A (a heartbeat received or a changed block), and only with *)
(*     its path to the drives.                                                 *)
(* Not modelled: reservations and the import (the fence keeps writes      *)
(* apart whatever the timing; the address is the part that rests on time *)
(* alone), the shared record, moves and the take on the word.             *)
(*                                                                         *)
(* Mutant HearIsAnswer: A counts any heartbeat it receives from B as an   *)
(* answer at the time it arrives (10.5 says why not: hearing alone proves *)
(* only one direction).                                                    *)
(***************************************************************************)
EXTENDS Integers, FiniteSets

CONSTANTS
  L, S, W,        \* liveness window, time to drop the address, watchdog reset (ticks)
  Aw,             \* the address deadline, by B's clock (11.3)
  Dm,             \* a message arrives within Dm + 1 ticks of its sending
  Dr,             \* a clock is at most Dr ticks from real time
  Boot,           \* ticks from A's reset until its agent runs again (holding nothing)
  MaxT, FaultBy, MaxFaults,
  HearIsAnswer    \* mutant

VARIABLES
  now, clk,
  aSt,            \* "serve" (holds the pool, hung or not), "down" (resetting), "back" (holds nothing)
  hung, lab, lba, pa, pb,
  cab, cba,       \* messages in flight: [v |-> value, age |-> ticks]
  bLast,          \* the newest send time of A's that B received (B names it in its heartbeats)
  bSign,          \* B's clock at its last sign of A, or at a read it could not make
  dc, bSeen,      \* A's disk heartbeat counter; the counter B last read
  aAck, aDisk,    \* A's clock: newest answered send, newest landed write
  stopped, stopAt, addrA, addrB, lastPet, downAt, faults

vars == <<now, clk, aSt, hung, lab, lba, pa, pb, cab, cba, bLast, bSign, dc, bSeen,
          aAck, aDisk, stopped, stopAt, addrA, addrB, lastPet, downAt, faults>>

Max(a, b) == IF a >= b THEN a ELSE b
MaxOf(T, d) == IF T = {} THEN d ELSE CHOOSE x \in T : \A y \in T : x >= y

Init ==
  /\ now = 0 /\ clk = [h \in {"A", "B"} |-> 0]
  /\ aSt = "serve" /\ hung = FALSE
  /\ lab = TRUE /\ lba = TRUE /\ pa = TRUE /\ pb = TRUE
  /\ cab = {} /\ cba = {}
  /\ bLast = 0 /\ bSign = 0 /\ dc = 0 /\ bSeen = 0
  /\ aAck = 0 /\ aDisk = 0
  /\ stopped = FALSE /\ stopAt = 0 /\ addrA = TRUE /\ addrB = FALSE
  /\ lastPet = 0 /\ downAt = 0 /\ faults = 0

(* Faults, before FaultBy, at most MaxFaults; a cut may be restored.      *)
Fault(x) == now <= FaultBy /\ faults < MaxFaults /\ faults' = faults + 1
CutAB  == lab /\ Fault(1) /\ lab' = FALSE /\ cab' = {}
            /\ UNCHANGED <<now, clk, aSt, hung, lba, pa, pb, cba, bLast, bSign, dc, bSeen, aAck, aDisk, stopped, stopAt, addrA, addrB, lastPet, downAt>>
CutBA  == lba /\ Fault(2) /\ lba' = FALSE /\ cba' = {}
            /\ UNCHANGED <<now, clk, aSt, hung, lab, pa, pb, cab, bLast, bSign, dc, bSeen, aAck, aDisk, stopped, stopAt, addrA, addrB, lastPet, downAt>>
CutPA  == pa /\ Fault(3) /\ pa' = FALSE
            /\ UNCHANGED <<now, clk, aSt, hung, lab, lba, pb, cab, cba, bLast, bSign, dc, bSeen, aAck, aDisk, stopped, stopAt, addrA, addrB, lastPet, downAt>>
CutPB  == pb /\ Fault(4) /\ pb' = FALSE
            /\ UNCHANGED <<now, clk, aSt, hung, lab, lba, pa, cab, cba, bLast, bSign, dc, bSeen, aAck, aDisk, stopped, stopAt, addrA, addrB, lastPet, downAt>>
Hang   == aSt = "serve" /\ ~hung /\ Fault(5) /\ hung' = TRUE
            /\ UNCHANGED <<now, clk, aSt, lab, lba, pa, pb, cab, cba, bLast, bSign, dc, bSeen, aAck, aDisk, stopped, stopAt, addrA, addrB, lastPet, downAt>>
Heal   == now <= FaultBy /\ (~lab \/ ~lba \/ ~pa \/ ~pb)
          /\ \E x \in {"ab", "ba", "pa", "pb"} :
               /\ lab' = (lab \/ x = "ab") /\ lba' = (lba \/ x = "ba")
               /\ pa' = (pa \/ x = "pa") /\ pb' = (pb \/ x = "pb")
          /\ UNCHANGED <<now, clk, aSt, hung, cab, cba, bLast, bSign, dc, bSeen, aAck, aDisk, stopped, stopAt, addrA, addrB, lastPet, downAt, faults>>

(* Messages: those of age Dm must arrive now; younger ones may.           *)
Arrive(c, dl) == /\ dl \subseteq c /\ \A m \in c : m.age = Dm => m \in dl
Age(c, dl) == {[v |-> m.v, age |-> m.age + 1] : m \in c \ dl}

Tick ==
  /\ now < MaxT /\ now' = now + 1
  /\ \E ia, ib \in {0, 1, 2} :
       /\ clk' = [clk EXCEPT !["A"] = @ + ia, !["B"] = @ + ib]
       /\ \A h \in {"A", "B"} : clk'[h] - now' <= Dr /\ now' - clk'[h] <= Dr
  /\ \E dab \in SUBSET cab, dba \in SUBSET cba :
     /\ Arrive(cab, dab) /\ Arrive(cba, dba)
     /\ LET aRun   == aSt = "serve" /\ ~hung
            echoes == {m.v : m \in dba}
            ack2   == IF ~aRun THEN aAck
                      ELSE IF HearIsAnswer /\ echoes # {} THEN clk'["A"]
                      ELSE Max(aAck, MaxOf(echoes, aAck))
            write  == aRun /\ pa
            disk2  == IF write THEN clk'["A"] ELSE aDisk
            alive  == clk'["A"] <= Max(ack2, disk2) + L
            stop2  == IF aRun THEN stopped \/ ~alive ELSE stopped
            at2    == IF aRun /\ ~stopped /\ ~alive THEN clk'["A"] ELSE stopAt
            pet2   == IF aRun /\ ~stop2 THEN now' ELSE lastPet
            reset  == aSt = "serve" /\ now' >= pet2 + W
            dc2    == IF write THEN dc + 1 ELSE dc
            sends  == (aRun \/ aSt = "back") /\ lab
            heard  == {m.v : m \in dab}
            bLast2 == MaxOf(heard \cup {bLast}, bLast)
            sign   == heard # {} \/ (pb /\ dc2 # bSeen) \/ ~pb
            sign2  == IF sign THEN clk'["B"] ELSE bSign
        IN
        /\ aAck' = ack2 /\ aDisk' = disk2 /\ dc' = dc2
        /\ stopped' = stop2 /\ stopAt' = at2 /\ lastPet' = pet2
        /\ aSt' = CASE reset -> "down"
                    [] aSt = "down" /\ now' >= downAt + Boot -> "back"
                    [] OTHER -> aSt
        /\ downAt' = IF reset THEN now' ELSE downAt
        /\ hung' = (hung /\ ~reset)
        /\ addrA' \in IF reset \/ ~addrA THEN {FALSE}
                      ELSE IF aRun /\ stop2 /\ clk'["A"] >= at2 + S THEN {FALSE}
                      ELSE IF aRun /\ stop2 THEN {TRUE, FALSE}
                      ELSE {TRUE}
        /\ cab' = Age(cab, dab) \cup (IF sends THEN {[v |-> clk'["A"], age |-> 0]} ELSE {})
        /\ cba' = Age(cba, dba) \cup (IF lba THEN {[v |-> bLast2, age |-> 0]} ELSE {})
        /\ bLast' = bLast2 /\ bSign' = sign2
        /\ bSeen' = IF pb THEN dc2 ELSE bSeen
        /\ addrB' = (addrB \/ (pb /\ clk'["B"] >= sign2 + Aw))
  /\ UNCHANGED <<lab, lba, pa, pb, faults>>

Next == Tick \/ CutAB \/ CutBA \/ CutPA \/ CutPB \/ Hang \/ Heal
Spec == Init /\ [][Next]_vars

TypeOK == /\ aSt \in {"serve", "down", "back"} /\ Cardinality(cab) <= Dm + 2
          /\ Cardinality(cba) <= Dm + 2

(* The safety question: never two addresses.                              *)
NoDualAddress == ~(addrA /\ addrB)

(* The availability question: at the end, with B able to reach the       *)
(* drives, someone serves the pool. Holds when MaxT leaves room for the   *)
(* last fault's consequences.                                              *)
Serves == now = MaxT => (addrA \/ addrB \/ ~pb)
=============================================================================
