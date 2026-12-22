--------------------------- MODULE ImportOutcome ---------------------------
(* RETIRED 2026-12-16 (the user's decision: no action once an import has   *)
(* started; protocol 11.2 step 2a). It checked the diverged-copies test,   *)
(* which is dropped. Kept as history; not part of the gate.               *)
(***************************************************************************)
(* The outcome of an import attempt (protocol 11.2 step 2a; fourteenth     *)
(* review U3, fifteenth V3 and V4, sixteenth B3 and B4).                  *)
(*                                                                         *)
(* One pool. A held it and reported its newest data at version av. B      *)
(* takes it in attempts 1..MaxAtt, each admitted on the newest report of  *)
(* A's it knows (adm). An attempt writes an opening record (journal and   *)
(* blocks, broadcast), checks itself, submits the middleware's import     *)
(* job, and ends in one outcome, decided once and journalled before it is *)
(* written: not opened, exported clean, exported in conflict, confirmed.  *)
(*                                                                         *)
(* What is abstracted: ownership, silence, fencing and the address are    *)
(* checked elsewhere (SharedDisk, ServerBeat, Resume). Here A writes a    *)
(* newer report only before B's job is submitted (after that B's preempt  *)
(* has fenced it) or while A serves after taking the pool itself; B learns *)
(* A's newest report at any moment, or never. A reads B's blocks at any    *)
(* moment, a returning drive showing an older attempt's record.           *)
(*                                                                         *)
(* Ground truth (ghosts): the job opened the pool (opened); the open was   *)
(* from stale data (div): A had a newer report than the admitting one,    *)
(* not built on B's own final list, or a drive of the required set was    *)
(* out of reach, so the open advanced stale drives past the newest ones   *)
(* and any later import that reaches them would lose data. A take is      *)
(* bad when it begins while a diverged open exists that the taker has the *)
(* evidence for: for B its journal and what it learned; for A its own     *)
(* report and the opening it read. A failed job may have written: it is   *)
(* an open for these purposes (not "not opened").                         *)
(*                                                                         *)
(* Faults: B's agent crashes (journal kept, the job and copy too); B's    *)
(* host restarts (the job and copy gone, no evidence left); A crashes;   *)
(* a drive of the required set is lost to B, or returns.                  *)
(*                                                                         *)
(* Mutants: JudgeFinal (B3: a late report is judged against the clean      *)
(* outcome's final list, so it never holds); DropInv (B4: a known         *)
(* invalidation is not written beside the opening); AbsenceOutcome (V4:   *)
(* after a host restart an opening with no recorded invalidation is       *)
(* recorded "not opened"); LooseSettle (an older attempt is settled by    *)
(* any newer opening, resolved or not); SupersedeClean (the retention    *)
(* rule before 2026-12-14: a newer opening of the author supersedes its  *)
(* older attempt's clean outcome, and the reader adopts the author's      *)
(* settled number, so a clean outcome the reader never read is lost).    *)
(*                                                                         *)
(* The rule checked (2026-12-14, found by this model): an outcome is      *)
(* carried until the peer acknowledges it, also after a newer attempt of  *)
(* its author begins; a reader settles only over outcomes it has read,   *)
(* or a confirmed outcome that subsumes them.                            *)
(***************************************************************************)
EXTENDS Naturals

CONSTANTS MaxAtt, MaxV, MaxFaults, JudgeFinal, DropInv, AbsenceOutcome, LooseSettle, SupersedeClean

Att == 1..MaxAtt
Outs == {"none", "nop", "clean", "conflict", "conf"}

VARIABLES
  av,      \* A's newest report version
  aSucc,   \* A's newest report is built on B's clean final list (A took from it)
  aUp, aServ,
  bk,      \* the newest report of A's that B knows
  n,       \* B's current attempt (0: none yet)
  adm,     \* [Att -> version]: the report each attempt was admitted on
  ph,      \* B's agent: "idle", "adm", "opening", "queued", "open", "wait"
  job,     \* "none", "queued", "running", "opened", "failed", "aborted"
  copy,    \* a kernel copy of the pool on B
  reqOK,   \* B reaches the required set
  inv,     \* [Att -> {"none", "pre", "post"}]: journal: invalidation recorded, before or after B saw the open
  out,     \* [Att -> Outs]: journal: the outcome, decided once
  bUp, hUp,
  pend,    \* [Att -> BOOLEAN]: an opening with no outcome whose evidence is gone (host restart): a possible open
  aSeen,   \* [Att -> [op: BOOLEAN, inv: BOOLEAN, out: Outs]]: what A read in B's blocks
  aSet,    \* the highest attempt A treats as settled
  opened,  \* ghost [Att -> BOOLEAN]
  div,     \* ghost [Att -> BOOLEAN]
  lostAt,  \* ghost [Att -> BOOLEAN]: B noticed a required drive lost before it saw the open
  bad, faults, tookA, tookB

vars == <<av, aSucc, aUp, aServ, bk, n, adm, ph, job, copy, reqOK, inv, out, bUp, hUp,
          pend, aSeen, aSet, opened, div, lostAt, bad, faults, tookA, tookB>>

NoSeen == [op |-> FALSE, inv |-> FALSE, out |-> "none"]
Init ==
  /\ av = 1 /\ aSucc = FALSE /\ aUp = TRUE /\ aServ = FALSE
  /\ bk = 1 /\ n = 0 /\ adm = [m \in Att |-> 0]
  /\ ph = "idle" /\ job = "none" /\ copy = FALSE /\ reqOK = TRUE
  /\ inv = [m \in Att |-> "none"] /\ out = [m \in Att |-> "none"]
  /\ bUp = TRUE /\ hUp = TRUE /\ pend = [m \in Att |-> FALSE]
  /\ aSeen = [m \in Att |-> NoSeen] /\ aSet = 0
  /\ opened = [m \in Att |-> FALSE] /\ div = [m \in Att |-> FALSE]
  /\ lostAt = [m \in Att |-> FALSE]
  /\ bad = FALSE /\ faults = 0 /\ tookA = FALSE /\ tookB = FALSE

Agent == bUp /\ hUp
Active == n > 0 /\ out[n] = "none" /\ ~pend[n]
(* A report of A's competes with attempt m: newer than its admitting one   *)
(* and not built on the attempt's own final list.                          *)
Competes(v, m) == v > adm[m] /\ ~aSucc

(* ---- Evidence each head holds ---- *)
(* B: its journal, and the newest report of A's it learned.               *)
BHoldOn(m) ==
  \/ out[m] = "conflict"
  \/ pend[m] /\ (Competes(bk, m) \/ inv[m] = "pre")
  \/ out[m] = "clean" /\ ~JudgeFinal /\ Competes(bk, m)
BHold == \E m \in 1..n : BHoldOn(m)
(* A: its own report, and what it read in B's blocks; an opening at or    *)
(* below its settled attempt is ignored.                                   *)
(* Settling ignores openings only: an outcome keeps its own tests (B3).   *)
AHoldOn(m) ==
  \/ aSeen[m].out = "conflict"
  \/ m > aSet /\ aSeen[m].op /\ aSeen[m].out = "none" /\ (Competes(av, m) \/ aSeen[m].inv)
  \/ aSeen[m].out = "clean" /\ ~JudgeFinal /\ Competes(av, m)
AHold == \E m \in Att : AHoldOn(m)
(* Ground truth: what the taker has the evidence for.                      *)
BKnows(m) == div[m] /\ (Competes(bk, m) \/ lostAt[m])
AKnows(m) == div[m] /\ aSeen[m].op /\ (Competes(av, m) \/ lostAt[m])

(* ---- B's attempt ---- *)
(* A new attempt: an automatic take. Not while an earlier attempt is a     *)
(* hold (a job or copy unaccounted for) or B holds the pool back.          *)
Admit ==
  /\ Agent /\ n < MaxAtt /\ ph = "idle" /\ reqOK /\ ~aServ
  /\ job \notin {"queued", "running"} /\ ~copy
  /\ n > 0 => out[n] # "conf"
  /\ ~BHold
  /\ bad' = (bad \/ \E m \in 1..n : BKnows(m))
  /\ n' = n + 1 /\ adm' = [adm EXCEPT ![n + 1] = bk] /\ ph' = "adm" /\ job' = "none"
  /\ tookB' = TRUE
  /\ UNCHANGED <<av, aSucc, aUp, aServ, bk, copy, reqOK, inv, out, bUp, hUp, pend, aSeen, aSet, opened, div, lostAt, faults, tookA>>

(* The opening record: journal, blocks, broadcast (T3, U1).               *)
Opening ==
  /\ Agent /\ ph = "adm" /\ ph' = "opening"
  /\ UNCHANGED <<av, aSucc, aUp, aServ, bk, n, adm, job, copy, reqOK, inv, out, bUp, hUp, pend, aSeen, aSet, opened, div, lostAt, bad, faults, tookA, tookB>>

(* B records an invalidation it learns: a newer report, a lost required   *)
(* drive. "pre" if it has not seen the job open.                          *)
Stamp(m) == IF ph = "open" \/ ph = "wait" THEN "post" ELSE "pre"
Learn ==
  /\ bk < av /\ bk' = av
  /\ inv' = IF Agent /\ Active /\ ph # "adm" /\ inv[n] = "none" /\ Competes(av, n)
            THEN [inv EXCEPT ![n] = Stamp(n)] ELSE inv
  /\ UNCHANGED <<av, aSucc, aUp, aServ, n, adm, ph, job, copy, reqOK, out, bUp, hUp, pend, aSeen, aSet, opened, div, lostAt, bad, faults, tookA, tookB>>
Notice ==
  /\ Agent /\ Active /\ ~reqOK /\ inv[n] = "none" /\ ph \in {"opening", "queued"}
  /\ inv' = [inv EXCEPT ![n] = "pre"] /\ lostAt' = [lostAt EXCEPT ![n] = TRUE]
  /\ UNCHANGED <<av, aSucc, aUp, aServ, bk, n, adm, ph, job, copy, reqOK, out, bUp, hUp, pend, aSeen, aSet, opened, div, bad, faults, tookA, tookB>>

(* Decide an outcome once: journal it; the blocks follow (aSeen reads it). *)
Decide(o) == out' = [out EXCEPT ![n] = o]

(* Submit: the attempt still valid and its required set answering, else  *)
(* "not opened" (never submitted).                                        *)
Submit ==
  /\ Agent /\ ph = "opening" /\ Active
  /\ IF inv[n] = "none" /\ reqOK /\ ~Competes(bk, n)
       THEN job' = "queued" /\ ph' = "queued" /\ UNCHANGED out
       ELSE Decide("nop") /\ ph' = "idle" /\ UNCHANGED job
  /\ UNCHANGED <<av, aSucc, aUp, aServ, bk, n, adm, copy, reqOK, inv, bUp, hUp, pend, aSeen, aSet, opened, div, lostAt, bad, faults, tookA, tookB>>

(* Queued, invalidated: abort; it succeeds only while still queued.       *)
Abort ==
  /\ Agent /\ ph = "queued" /\ inv[n] # "none" /\ job = "queued"
  /\ job' = "aborted"
  /\ UNCHANGED <<av, aSucc, aUp, aServ, bk, n, adm, ph, copy, reqOK, inv, out, bUp, hUp, pend, aSeen, aSet, opened, div, lostAt, bad, faults, tookA, tookB>>

(* The middleware, whether or not the agent runs.                         *)
JobRun ==
  /\ hUp
  /\ job = "queued"
  /\ job' = "running"
  /\ UNCHANGED <<av, aSucc, aUp, aServ, bk, n, adm, ph, copy, reqOK, inv, out, bUp, hUp, pend, aSeen, aSet, opened, div, lostAt, bad, faults, tookA, tookB>>
OpenNow == /\ opened' = [opened EXCEPT ![n] = TRUE]
           /\ div' = [div EXCEPT ![n] = Competes(av, n) \/ ~reqOK]
           /\ lostAt' = [lostAt EXCEPT ![n] = @ \/ (~reqOK /\ inv[n] = "pre")]
JobOpen ==
  /\ hUp
  /\ job = "running"
  /\ job' = "opened"
  /\ copy' = TRUE
  /\ OpenNow
  /\ UNCHANGED <<av, aSucc, aUp, aServ, bk, n, adm, ph, reqOK, inv, out, bUp, hUp, pend, aSeen, aSet, bad, faults, tookA, tookB>>
JobFail ==
  /\ hUp
  /\ job = "running"
  /\ job' = "failed"
  /\ OpenNow
  /\ UNCHANGED <<av, aSucc, aUp, aServ, bk, n, adm, ph, copy, reqOK, inv, out, bUp, hUp, pend, aSeen, aSet, bad, faults, tookA, tookB>>

(* The agent reads the job's end (also after its own restart).            *)
SeeEnd ==
  /\ Agent /\ Active /\ ph \in {"queued", "opening", "adm", "idle"} /\ job \in {"opened", "failed", "aborted"}
  /\ CASE job = "aborted" -> Decide("nop") /\ ph' = "idle"
       [] job = "opened"  -> ph' = "open" /\ UNCHANGED out
       [] job = "failed"  -> Decide(IF inv[n] = "pre" \/ Competes(bk, n) THEN "conflict" ELSE "clean")
                             /\ ph' = "idle"
  /\ UNCHANGED <<av, aSucc, aUp, aServ, bk, n, adm, job, copy, reqOK, inv, bUp, hUp, pend, aSeen, aSet, opened, div, lostAt, bad, faults, tookA, tookB>>

(* The last check (step 7): confirmed, or the copy is exported.           *)
Confirm ==
  /\ Agent /\ ph = "open" /\ Active /\ copy /\ inv[n] = "none" /\ ~Competes(bk, n)
  /\ Decide("conf") /\ ph' = "idle"
  /\ UNCHANGED <<av, aSucc, aUp, aServ, bk, n, adm, job, copy, reqOK, inv, bUp, hUp, pend, aSeen, aSet, opened, div, lostAt, bad, faults, tookA, tookB>>
(* Export: a losing copy, or a take given up (any reason). The outcome is *)
(* decided after the export is read back, on what is known then (V3).     *)
Export ==
  /\ Agent /\ ph = "open" /\ Active /\ copy
  /\ copy' = FALSE /\ job' = "none" /\ ph' = "idle"
  /\ Decide(IF inv[n] = "pre" \/ Competes(bk, n) THEN "conflict" ELSE "clean")
  /\ UNCHANGED <<av, aSucc, aUp, aServ, bk, n, adm, reqOK, inv, bUp, hUp, pend, aSeen, aSet, opened, div, lostAt, bad, faults, tookA, tookB>>

(* ---- A ---- *)
(* A newer report: before B's job is submitted (then B's preempt has      *)
(* fenced A), or while A serves the pool it took itself.                   *)
AReport ==
  /\ aUp /\ av < MaxV
  /\ aServ \/ (job = "none" /\ ~copy /\ (IF n = 0 THEN TRUE ELSE out[n] = "none") /\ ~tookA)
  /\ av' = av + 1
  /\ aSucc' = aServ
  /\ UNCHANGED <<aUp, aServ, bk, n, adm, ph, job, copy, reqOK, inv, out, bUp, hUp, pend, aSeen, aSet, opened, div, lostAt, bad, faults, tookA, tookB>>
(* A reads B's blocks: the current attempt, or an older one on a drive     *)
(* that returns. B's blocks carry the opening, the invalidation beside it *)
(* (B4) and the outcome; a possible open is an opening with no outcome.    *)
Pub(m) == [op |-> TRUE, inv |-> inv[m] = "pre" /\ ~DropInv, out |-> out[m]]
(* The highest attempt settled by a view of the outcomes: every one up to *)
(* it resolved, or a confirmed one, which subsumes those before it.        *)
SettledBy(o(_)) ==
  LET ok(m) == m = 0 \/ o(m) = "conf" \/ \A k \in 1..m : o(k) # "none"
  IN CHOOSE m \in 0..MaxAtt : ok(m) /\ \A j \in (m + 1)..MaxAtt : ~ok(j)
Max2(x, y) == IF x > y THEN x ELSE y
ARead(m) ==
  /\ aUp /\ m \in 1..n /\ adm[m] > 0
  /\ ph # "adm" \/ m < n
  /\ aSeen' = [aSeen EXCEPT ![m] = Pub(m)]
  (* Settling: up to an attempt resolved by an outcome, every earlier one *)
  (* resolved too; a confirmed outcome subsumes those before it (its     *)
  (* author knew of them). LooseSettle: any newer opening settles.        *)
  /\ LET bo(k) == IF k <= n THEN out[k] ELSE "none"
         so(k) == aSeen'[k].out IN
     aSet' = IF LooseSettle /\ m > 1 THEN Max2(aSet, m - 1)
             ELSE IF SupersedeClean THEN Max2(aSet, SettledBy(bo))
             ELSE Max2(aSet, SettledBy(so))
  /\ UNCHANGED <<av, aSucc, aUp, aServ, bk, n, adm, ph, job, copy, reqOK, inv, out, bUp, hUp, pend, opened, div, lostAt, bad, faults, tookA, tookB>>
(* A takes the pool itself (its start, 15.2; a take back): only while B    *)
(* holds no job or copy and has confirmed nothing, and A holds no reason  *)
(* to hold the pool back.                                                   *)
ATake ==
  /\ aUp /\ ~aServ /\ n > 0
  /\ ~(hUp /\ (copy \/ job \in {"queued", "running"} \/ Active))
  /\ out[n] # "conf"
  (* A fresh read (a start's two rotations, a take's majority sweep):     *)
  (* what B's blocks carry now for its current attempt (B's blocks keep   *)
  (* the mark and the outcome through B's restarts).                      *)
  (* and every attempt it has not settled, whose outcome B carries until  *)
  (* A has read it (SupersedeClean: only the newest attempt).             *)
  /\ \A m \in 1..n : m <= aSet \/ aSeen[m] = Pub(m) \/ (SupersedeClean /\ m < n)
  /\ ~AHold
  /\ bad' = (bad \/ \E m \in Att : AKnows(m))
  /\ aServ' = TRUE /\ tookA' = TRUE
  /\ UNCHANGED <<av, aSucc, aUp, bk, n, adm, ph, job, copy, reqOK, inv, out, bUp, hUp, pend, aSeen, aSet, opened, div, lostAt, faults, tookB>>

(* ---- Faults ---- *)
Fault == faults < MaxFaults /\ faults' = faults + 1
BCrash ==
  /\ bUp
  /\ Fault
  /\ bUp' = FALSE
  /\ ph' = IF ph = "adm" THEN "idle" ELSE ph
  /\ out' = IF ph = "adm" THEN [out EXCEPT ![n] = "nop"] ELSE out
  /\ UNCHANGED <<av, aSucc, aUp, aServ, bk, n, adm, job, copy, reqOK, inv, hUp, pend, aSeen, aSet, opened, div, lostAt, bad, tookA, tookB>>
BRestart ==
  /\ ~bUp
  /\ hUp
  /\ bUp' = TRUE
  /\ UNCHANGED <<av, aSucc, aUp, aServ, bk, n, adm, ph, job, copy, reqOK, inv, out, hUp, pend, aSeen, aSet, opened, div, lostAt, bad, faults, tookA, tookB>>
(* The host restarts: no job, no copy, no evidence. An opening with no     *)
(* outcome stays a possible open (V4); AbsenceOutcome: recorded "not      *)
(* opened" when no invalidation was recorded.                              *)
HostReset ==
  /\ hUp
  /\ Fault
  /\ hUp' = FALSE
  /\ bUp' = FALSE
  /\ job' = "none" /\ copy' = FALSE
  (* Submitted (the journal records it before asking): a possible open;   *)
  (* not yet submitted: "not opened", by the journal (HostUp).            *)
  /\ IF n > 0 /\ out[n] = "none" /\ ph \in {"queued", "open"}
       THEN IF AbsenceOutcome /\ inv[n] = "none"
              THEN out' = [out EXCEPT ![n] = "nop"] /\ UNCHANGED pend
              ELSE pend' = [pend EXCEPT ![n] = TRUE] /\ UNCHANGED out
       ELSE UNCHANGED <<out, pend>>
  /\ ph' = "idle"
  /\ UNCHANGED <<av, aSucc, aUp, aServ, bk, n, adm, reqOK, inv, aSeen, aSet, opened, div, lostAt, bad, tookA, tookB>>
HostUp ==
  /\ ~hUp
  /\ hUp' = TRUE
  /\ bUp' = TRUE
  /\ out' = IF n > 0 /\ out[n] = "none" /\ ~pend[n] THEN [out EXCEPT ![n] = "nop"] ELSE out
  /\ UNCHANGED <<av, aSucc, aUp, aServ, bk, n, adm, ph, job, copy, reqOK, inv, pend, aSeen, aSet, opened, div, lostAt, bad, faults, tookA, tookB>>
ACrash ==
  /\ aUp
  /\ Fault
  /\ aUp' = FALSE
  /\ aServ' = FALSE
  /\ UNCHANGED <<av, aSucc, bk, n, adm, ph, job, copy, reqOK, inv, out, bUp, hUp, pend, aSeen, aSet, opened, div, lostAt, bad, faults, tookA, tookB>>
ARestart ==
  /\ ~aUp
  /\ aUp' = TRUE
  /\ UNCHANGED <<av, aSucc, aServ, bk, n, adm, ph, job, copy, reqOK, inv, out, bUp, hUp, pend, aSeen, aSet, opened, div, lostAt, bad, faults, tookA, tookB>>
DriveLost ==
  /\ reqOK
  /\ Fault
  /\ reqOK' = FALSE
  /\ UNCHANGED <<av, aSucc, aUp, aServ, bk, n, adm, ph, job, copy, inv, out, bUp, hUp, pend, aSeen, aSet, opened, div, lostAt, bad, tookA, tookB>>
DriveBack ==
  /\ ~reqOK
  /\ reqOK' = TRUE
  /\ UNCHANGED <<av, aSucc, aUp, aServ, bk, n, adm, ph, job, copy, inv, out, bUp, hUp, pend, aSeen, aSet, opened, div, lostAt, bad, faults, tookA, tookB>>

Next ==
  \/ Admit \/ Opening \/ Learn \/ Notice \/ Submit \/ Abort \/ JobRun \/ JobOpen \/ JobFail
  \/ SeeEnd \/ Confirm \/ Export \/ AReport \/ ATake \/ \E m \in Att : ARead(m)
  \/ BCrash \/ BRestart \/ HostReset \/ HostUp \/ ACrash \/ ARestart \/ DriveLost \/ DriveBack

Spec == Init /\ [][Next]_vars

(* No automatic take begins while a diverged open exists that the taker   *)
(* has the evidence for.                                                   *)
NoBlindTake == ~bad
(* An outcome, once decided, never changes (U3).                          *)
OutcomeOnce == [][\A m \in Att : out[m] # "none" => out'[m] = out[m]]_vars
(* A confirmed attempt was not invalidated when it was confirmed.         *)
ConfValid == \A m \in Att : out[m] = "conf" => inv[m] = "none"
(* Witnesses, expected violated: B takes again after a possible open with *)
(* no newer report (V4); A takes after B's attempt; B takes after A took   *)
(* from its clean final list and reported on it (B3's successor).          *)
NoRetakeAfterUnknown == ~(n = 2 /\ pend[1] /\ ~div[1])
NoATake == ~tookA
NoSuccessorTake == ~(n = 2 /\ out[1] = "clean" /\ aSucc)
=============================================================================
