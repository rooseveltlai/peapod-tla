(*
TIMING DRAFT -- 2026-12-10 -- definitions to paste into MC_apa

STATUS / LIMITS

This is a candidate strengthening, NOT a completed inductive proof. No TLC,
Apalache, Java, or remote execution was used. The local part below has an
action-by-action preservation argument. Five explicitly separated bridge
candidates are the remaining proof obligations; their preservation is NOT
established by the local part. Including a bridge in TimingFacts does not
prove it. In particular, this draft must not be described as having closed
IndInv /\ NextH => IndInv'.

FALSE REACHABLE-STATE SHORTCUTS (do not add these)

F1. Fresh(r) /\ shown[Peer(r)] => seenAgo[r] = 0 is false. After a
    comparable scan has consumed a round, Tick can leave count 1; the next
    period's early scan sees no change, and a later peer round sets shown.
    Fresh still describes the earlier pass. NetCut permits this ordering.
F2. Every scan is covered is false after Restart: the first sample makes
    a baseline; ReadsPeer uses based BEFORE that scan.
F3. BeatsDone orders each scan after the peer's round is false. Its two
    flags assert completion within a period, not that ordering.

The supplied LagNow counterexample is a counterexample to induction, not
evidence that LagNow is false on a reachable execution. Its particular
state (positive seenAgo with no baseline anywhere) violates
TimingSomeBaseline below. Merely excluding that state is insufficient:
a baseline on a drive outside Held(peer) does not make a first sample of
a held drive comparable. TimingBaselineDebt handles that distinction.
No new candidate below is asserted to have a known reachable violation.

SUSPECTED PROTOCOL / ABSTRACTION ISSUE, SEPARATE FROM FALSE FACTS

Unhang preserves scanned, covered, based and seenAgo. A hang and recovery
within one period can therefore leave Fresh true for a pre-hang pass.
quiet := 2 blocks Import/Clear/Raise/Resume, but not ClaimSilent/Reg/Pre.
This is an execution-time freshness question worth testing against the
protocol; it is NOT a demonstrated double-writer trace. Do not silently
strengthen Fresh or assume Unhang made a new pass. Likewise EnclOff(FALSE)
can erase the whole current held population without erasing an earlier
credit. Empty current Held is not evidence that the earlier credit was
received. The bridge obligations below retain these two difficult cases.

SCOPE AND INTEGRATION

Only ConstInit's two drives, one pool, H=2, L=S=W=1, Persist={}, mutants
off, no ForeignImport. In this scope a strict-majority credited round
writes EVERY drive it holds. This is deliberately not a majority proof
for larger pools, multiple pools, or mixed persistence.

All names are prefixed, so this fragment introduces no duplicate of an
existing wrapper definition. Paste immediately before Facts (after the
existing record/copy facts and unused Lag definitions). In MC_apa:
  - remove LagNow, LagLast, LagFresh and LagAlive from Facts;
  - keep the other Facts, LocalExpiry, GainNeedsTwoPeriods and the claims;
  - conjoin TimingFacts to Facts; it already includes TimingType, so
    TypeAll need not refer forward to a later definition;
  - use TimingInitH, TimingNextH, TimingSpecH instead of InitH, NextH, SpecH.
TimingNextH is a replacement for NextH, not an extra conjunct of it.
The old Mark/Pending/Lag definitions may remain unused while comparing.

For staged checking, TimingLocalFacts is the local candidate; the five
conjuncts of TimingBridgeCandidates should be tested individually before
promoting them. The last two concern copy/release closure as well as time.
*)

(* The pass record is proof history, never read by a SharedDisk action.
   It records INPUTS to the latest Scan, not current paths/holders. A Tick
   invalidates both heads' records; Restart invalidates its own record.
   Unhang deliberately preserves it, just as it preserves Fresh.
   compared contains only drives with a pre-existing baseline. *)
\* @typeAlias: timingPass = {valid: Bool, held: Set(Str), read: Set(Str), compared: Set(Str), marked: Set(Str), cover: Bool, signed: Bool, count: Int, selfQuiet: Int, peerQuiet: Int};
TimingAliases == TRUE

VARIABLE
  \* @type: Str -> $timingPass;
  timingPass

TimingEmptyPass ==
  [valid |-> FALSE, held |-> {}, read |-> {}, compared |-> {},
   marked |-> {}, cover |-> FALSE, signed |-> FALSE, count |-> 0,
   selfQuiet |-> 2, peerQuiet |-> 2]

TimingMark(r, d) == unseen[r][d] \/ moved[r][d]
TimingAllBased(r) == \A d \in Drives : based[r][d]

TimingSample(r) ==
  [valid |-> TRUE,
   held |-> Held(Peer(r)),
   read |-> {d \in Drives : ReachD(r, d)},
   compared |-> {d \in Drives : ReachD(r, d) /\ based[r][d]},
   marked |-> {d \in Drives : TimingMark(r, d)},
   cover |-> ReadsPeer(r), signed |-> Sign(r), count |-> seenAgo[r],
   selfQuiet |-> quiet[r], peerQuiet |-> quiet[Peer(r)]]

TimingType ==
  timingPass \in [Heads ->
    [valid : BOOLEAN, held : SUBSET Drives, read : SUBSET Drives,
     compared : SUBSET Drives, marked : SUBSET Drives,
     cover : BOOLEAN, signed : BOOLEAN, count : 0..SeenCap,
     selfQuiet : 0..2, peerQuiet : 0..2]]

TimingInit == timingPass = [r \in Heads |-> TimingEmptyPass]
TimingKeepNext == UNCHANGED timingPass
TimingTickNext == timingPass' = [r \in Heads |-> TimingEmptyPass]
TimingRestartNext(r) ==
  timingPass' = [timingPass EXCEPT ![r] = TimingEmptyPass]
TimingScanNext(r) ==
  timingPass' = [timingPass EXCEPT ![r] = TimingSample(r)]

(* Exactly Act without Scan and Restart. Enumerating the alternatives
   avoids inferring an event from a changed variable: a valid Scan need
   not change a counter, and Restart need not change scanned. *)
TimingOtherAct ==
  \/ NetBeat \/ NetCut \/ NetHeal \/ EnclOn
  \/ \E d \in Drives : DriveDie(d)
  \/ \E k \in BOOLEAN : EnclOff(k)
  \/ \E h \in Heads :
       \/ DiskBeat(h) \/ StopNotAlive(h) \/ WatchdogReset(h)
       \/ Crash(h) \/ Hang(h) \/ Unhang(h) \/ GuestOut(h)
       \/ \E X \in SUBSET Drives : PathCut(h, X)
       \/ \E d \in Drives : PathHeal(h, d) \/ Answer(h, d) \/ Evict(h, d)
       \/ \E p \in Pools :
            \/ KeyGone(h, p) \/ Export(h, p) \/ Clear(h, p) \/ Resume(h, p)
            \/ Suspend(h, p) \/ Reclaim(h, p)
            \/ Release(h, p) \/ FinishRelease(h, p)
            \/ ClaimSilent(h, p) \/ TakeReleased(h, p) \/ ServeOwn(h, p)
            \/ Import(h, p) \/ ImportDone(h, p) \/ ImportFail(h, p)
            \/ Raise(h, p) \/ Abandon(h, p) \/ ForeignImport(h, p)
            \/ \E d \in Mem(p) :
                 \/ Reg(h, p, d) \/ Pre(h, p, d)
                 \/ ReReg(h, p, d) \/ ReTake(h, p, d)
                 \/ ReadBack(h, d) \/ ReclaimMissing(h, p, d)

TimingActH ==
  \/ TimingOtherAct /\ TimingKeepNext
  \/ \E r \in Heads : Scan(r) /\ TimingScanNext(r)
  \/ \E r \in Heads : Restart(r) /\ TimingRestartNext(r)

TimingInitH == InitH /\ TimingInit
TimingNextH ==
  /\ CgenNext /\ LastRelNext /\ LostNext
  /\ \/ Tick /\ EndNext(TRUE) /\ TimingTickNext
     \/ TimingActH /\ EndNext(FALSE)
TimingSpecH == TimingInitH /\ [][TimingNextH]_<<vars, cgen, lastRel, timingPass>>

(* LOCAL FACT A: a successful disk credit covers the entire held set.
   Landed is a subset of Held, whose size is 0, 1, or 2. Strict majority
   excludes size 0 and requires all members for sizes 1 and 2. This is a
   state identity in this configuration, preserved by EVERY action.
   Do not generalize TimingPending's universal quantifier to >2 drives. *)
TimingCreditFull ==
  \A q \in Heads : Credit(q) => Held(q) # {} /\ Landed(q) = Held(q)

(* LOCAL FACT B: positive silence requires at least one baseline, not all
   baselines, and not necessarily a baseline on a currently held drive.
   Init has all baselines. Only Tick increases seenAgo; covered supplies
   a real nonempty read set via TimingPassFacts. Scan adds baselines;
   NetBeat resets the count; Restart clears both count and baselines.
   Crash/down states are excluded. Every other action preserves these
   variables, except that Tick can reset the count and Scan can reset it.
   This excludes the specific all-unbased induction counterexample. *)
TimingSomeBaseline ==
  \A r \in Heads : (up[r] /\ seenAgo[r] > 0) =>
    \E d \in Drives : based[r][d]

(* LOCAL FACT C: what the pass record actually certifies.
   Paths and Held may change after the pass: no equality with their
   CURRENT values is asserted. Between Ticks, a count can only decrease;
   quiet can only stay or be set to 2 by Restart/Unhang. A signed pass
   therefore leaves count 0 for the rest of its lifetime. See cases P
   below for every writer of these variables. *)
TimingPassFacts ==
  \A r \in Heads :
    /\ covered[r] = timingPass[r].cover
    /\ timingPass[r].cover => timingPass[r].valid
    /\ timingPass[r].valid =>
         /\ scanned[r]
         /\ timingPass[r].compared \subseteq timingPass[r].read
         /\ \A d \in timingPass[r].read : based[r][d]
         /\ seenAgo[r] <= timingPass[r].count
         /\ quiet[r] >= timingPass[r].selfQuiet
         /\ quiet[Peer(r)] >= timingPass[r].peerQuiet
         /\ timingPass[r].signed =
              (timingPass[r].compared \cap timingPass[r].marked # {})
         /\ timingPass[r].signed => seenAgo[r] = 0
         /\ timingPass[r].cover =
              (IF timingPass[r].held = {}
               THEN timingPass[r].read # {}
               ELSE Half(timingPass[r].compared \cap timingPass[r].held,
                         timingPass[r].held))

(* A useful definitional lemma, not a scheduling assumption. With every
   baseline installed, a further scan in this period needs a sign: the
   Scan guard is ~scanned \/ ~ScanDone. This is what stops a second,
   unchanged scan from turning a baseline-only read into usable cover. *)
TimingComparableScan ==
  \A r \in Heads : TimingAllBased(r) => (ScanDone(r) <=> ~Sign(r))

(* Pending is universal here, including the vacuous empty-held case.
   New reservations add a marked member, peer preemption removes members,
   EnclOff(FALSE) removes every member. None of these is a receipt.
   In particular TimingPending is NOT proof of a future sign if Held is
   empty. A first sample may consume an unbased member without a sign. *)
TimingPending(r) ==
  \A d \in Held(Peer(r)) : TimingMark(r, d) \/ ~based[r][d]

(* The precise local exception for a swallowed first sample. At positive
   count, SomeBaseline leaves at most ONE unbased drive. A nonsigning scan
   that consumes that drive installs the last baseline. If it breaks
   Pending, it cannot have covered: any comparable held drive it read
   would have been marked and supplied Sign. The scan has occurred, so a
   further nonsigning scan is disabled by TimingComparableScan.
   This debt expires at Tick for a running reader: uncovered resets the
   count. It MUST NOT simply expire for a hung reader; TimingLast has the
   separate hung/warmup alternatives for that case. *)
TimingBaselineDebt(r) ==
  scanned[r] /\ ~covered[r] /\ TimingAllBased(r)

(* LOCAL FACT D, replacement for LagNow. A current credit either leaves
   count zero, leaves all currently held drives pending, or was swallowed
   in the one remaining baseline read described above. No numeric bound
   of 0 or 1 is asserted after that exceptional read. *)
TimingNow ==
  \A r \in Heads : (up[r] /\ shown[Peer(r)] /\ seenAgo[r] > 0) =>
    TimingPending(r) \/ TimingBaselineDebt(r)

(* LOCAL FACT E, replacement for LagLast. After a visible period, a reader
   above count 1 still has pending evidence or baseline debt, unless it
   is hung or has not finished its own two-period recovery. Those last
   alternatives are essential: Tick freezes hung readers, and Unhang
   does not erase their old pass or old count.
   Tick proves this from TimingNow, not from an imagined ordering inside
   BeatsDone. For an active covered reader, debt is impossible; an active
   uncovered reader resets to zero; a hung reader takes the hung branch.
   Any quiet' <= 1 requires shown in the period just ended. *)
TimingLast ==
  \A r \in Heads :
    (up[r] /\ quiet[Peer(r)] <= 1 /\ seenAgo[r] > 1) =>
      \/ TimingPending(r)
      \/ TimingBaselineDebt(r)
      \/ hung[r]
      \/ quiet[r] > 0

(* LOCAL FACT F, replacement for the overstrong LagFresh. This is about
   the held population at the actual deciding pass, not Held NOW.
   A ready reader with high silence beside a recently visible peer must
   have covered an EMPTY peer population. Otherwise TimingLast forces
   pending comparable evidence (Sign), or a baseline read with no cover.
   A later round may set Pending again, but cannot rewrite this record.
   This deliberately allows count 2; Aw=3 must be justified separately.
   It says nothing about an unready reader, including a recovered hang. *)
TimingFreshPopulation ==
  \A r \in Heads :
    (Agent(r) /\ quiet[r] = 0 /\ quiet[Peer(r)] <= 1
     /\ Fresh(r) /\ seenAgo[r] > 1) => timingPass[r].held = {}

TimingLocalFacts ==
  /\ TimingType /\ TimingCreditFull /\ TimingSomeBaseline
  /\ TimingPassFacts /\ TimingComparableScan
  /\ TimingNow /\ TimingLast /\ TimingFreshPopulation

(*
ACTION-BY-ACTION PRESERVATION OF THE LOCAL PART

For each case, A and ComparableScan are state identities. B is
SomeBaseline; P is PassFacts; N is Now; L is Last; F is FreshPopulation.
History updates above are part of these arguments. No other action is
being assumed between the action named here and its post-state.

Init:
  B: all based, counts 0. P: invalid records, covered false. N/L/F:
  antecedent counts false. TimingType follows the constants and samples.

Tick:
  P/F: invalidate every record and clear covered/scanned; F is vacuous.
  B: an increase needs covered. P makes the saved read nonempty and its
  members based; Tick preserves based. Other active readers reset to 0.
  N: shown' is false. L: quiet'[q] <= 1 implies shown[q]. If r is down,
  exclude it; if hung, use that branch. Otherwise an uncovered reader
  resets, and a covered reader above 1 had positive count and N before
  Tick. Debt contradicts covered, so Pending survives. Caps only weaken
  the inequalities. BeatsDone is not used to put a scan after a round.

NetBeat:
  B/N/L/F: both counts become 0. P: counts only decrease; quiet and the
  actual saved passes stay. shown and aliveAgo are reset consistently.

DiskBeat(q):
  B/P unchanged. For reader Peer(q), a credited round marks all Held(q)
  by A, establishing N even at a large count and even after an early scan.
  A noncredited round only adds unseen. For q as reader, nothing changes.
  L is preserved by adding marks; F refers to a saved pass, not these new
  marks or current Held. Credit never changes quiet in this action.

Scan(r):
  P is captured from PRE-state based/marks/Held. Baselines grow, proving
  B; a sign resets the count, making N/L/F immediate for this reader.
  Without Sign, Pending can lose only unbased read members. At positive
  count B leaves at most one such member. If Pending fails afterwards,
  that read completed all baselines and the pre-scan comparable held
  intersection was empty, hence covered'=false: debt holds. If debt held
  before, AllBased and scanned make a nonsigning Scan impossible.
  L's warmup alternative is unchanged; its hung alternative cannot be
  used by Scan's Agent guard. For F, assume post-count >1 and both quiet
  conditions. Apply pre-L: the warmup/hung alternatives are unavailable.
  With nonempty Held, covering Pending forces Sign; debt cannot be scanned
  without Sign. Thus the saved Held is empty. Other reader's facts are
  unchanged: this action neither changes its marks nor the reservations.

Pre(h,p,d), ReTake(h,p,d), ReclaimMissing(h,p,d):
  B/P/F unchanged. For reader Peer(h), a genuinely added Held(h) member
  has moved'=TRUE; other members keep their marks. For reader h, Held of
  its peer loses d; restricting a universal Pending preserves it. Existing
  debt is unchanged in both directions. N/L follow without assuming that
  the new reservation credited a round. A command does NOT clear unseen
  or moved; it removes a member from a population, not a stored mark.

EnclOff(TRUE):
  B/P/N/L/F unchanged. Current reach disappears, but a recorded pass does
  not retroactively change. ComparableScan remains a state identity.
EnclOff(FALSE):
  Same, except both Held sets become empty (Persist={}); Pending becomes
  vacuously true. This explains why N/L alone cannot prove the deadline.
EnclOn:
  B/P/N/L/F unchanged. A new Scan may now be possible; it is a separate
  action, covered by the Scan case, not an automatic observation here.

Crash(h), WatchdogReset(h):
  B/N/L/F for reader h lose up/Agent; for its peer the relevant marks,
  counts, shown and quiet stay. P remains valid: Crash does not clear
  baselines, scanned or covered. Copies disappear, but Held need not.
Restart(h):
  B/N/L/F for reader h use count 0. P for h is invalidated and covered is
  false. For the other reader, shown[h]=false makes N vacuous and
  quiet[h]=2 makes L/F vacuous; its saved peerQuiet lower bound still
  holds. Restart clears ONLY h's received marks/baselines, not its peer's.
Hang(h):
  B/P/N unchanged. L gains its hung alternative. F for reader h loses
  Agent; the other reader's F is unchanged. No expiry/reset is invented.
Unhang(h):
  B/P/N unchanged except shown[h]=false removes the peer's N antecedent.
  L for reader h takes quiet[h]>0; L/F for the peer lose their quiet[h]
  antecedent. F for h is disabled by quiet[h]=2. P is retained, including
  a possibly stale Fresh pass. This is why L cannot omit warmup.

PathCut(h,X), PathHeal(h,d):
  B/P/N/L/F unchanged: all use stored pass inputs or marks/baselines and
  reservations, not equality to current reach. A subsequent Scan has its
  own proof. PathHeal can enable a first baseline; it does not set it.
DriveDie(d):
  Disabled by DeadDrive=FALSE. Even if admitted, it has the same local
  preservation argument as PathCut on both heads; that does not extend
  the bridge claims to a different configuration.
NetCut, NetHeal:
  B/P/N/L/F unchanged. NetHeal alone is not NetBeat and resets no count.

StopNotAlive(h), KeyGone(h,p):
  Only addresses change; all local facts are unchanged.
Export(h,p), Suspend(h,p), Clear(h,p), Resume(h,p):
  Copies, suspension, addresses/read-backs change; all local facts are
  unchanged. In particular Clear/Resume do not manufacture visibility.
Reclaim(h,p):
  Only the record changes; all local facts are unchanged.
Release(h,p), FinishRelease(h,p):
  Record/copy/address/release bookkeeping changes; reservations and the
  timing inputs stay. All local facts are unchanged. FinishRelease is
  also disabled by MutantStateOff, but no reliance on that is necessary.
Answer(h,d), GuestOut(h), Evict(h,d):
  Registrants/guest bookkeeping change, not resv or any heartbeat mark.
  All local facts stay. An Answer is not a credited DiskBeat or a Sign.
ClaimSilent(h,p), TakeReleased(h,p), ServeOwn(h,p):
  Attempt/record/read-back bookkeeping only; all local facts stay.
Reg(h,p,d), ReReg(h,p,d), ReadBack(h,d):
  Registrants/read-backs/tkWait only; all local facts stay. Neither a
  read-back nor a registration is Scan or a credited heartbeat.
Import(h,p), ImportDone(h,p), ImportFail(h,p):
  Jobs/copies/attempts/missing members change; all local facts stay.
  Completion can run with a hung agent; none of the local arguments
  accidentally requires its Agent predicate.
Raise(h,p), Abandon(h,p):
  Addresses/attempts/registrants change; all local facts stay. Abandon
  removes nonholder registrations, never a held reservation.
ForeignImport(h,p):
  Disabled by FaultKinds. Its timing variables would be unchanged, but
  admitting it invalidates the copy arguments below.

LostNext, EndNext, CgenNext, LastRelNext:
  These update disjoint history/bookkeeping, not the local timing facts.
  EndNext still matters to the COPY proof: it is not optional abandonment.
*)

(* A peer copy harmless to a new live copy: no job, and any imported
   remainder is suspended with its address down. This intentionally
   permits a lost-path giver's stopped remainder. *)
TimingPeerStopped(r, p) ==
  LET q == Peer(r) IN
    /\ p \notin pend[q]
    /\ p \in imported[q] => p \in susp[q] /\ p \notin addr[q]

(* BRIDGE 1 -- CONJECTURAL, preservation not closed.
   A ready reader spending the full deadline finds no live peer copy or
   job. The surviving suspended-release case is explicitly permitted.
   This replaces the intended USE of LagAlive, not its invalid scalar
   comparison. Import by silence needs this; LocalExpiry alone only
   bounds the OTHER clock and does not prove it.

   Tick obligation: with r's ready, covering count about to reach 3,
   prove either the peer already stopped or its next aliveAgo violates
   Tick's holding/address guard. Need a relation BEFORE that increment;
   citing this postcondition or LocalExpiry is circular.
   Scan obligation: a newly fresh pass at count 3 must establish the
   exclusion, including an empty held set and a baseline-consuming pass.
   Holder-change obligation: q may lose the last held member after its
   last credit, or acquire a new marked member after r's pass.
   Import/Clear obligation: q cannot gain a live copy behind the existing
   fresh deadline; this is where two-period visibility must be connected
   to the deciding scan. TimingNow/Last have a vacuous-empty escape and
   do not yet discharge these obligations. *)
TimingDeadlineCopy ==
  \A r \in Heads, p \in Pools :
    (Agent(r) /\ quiet[r] = 0 /\ Fresh(r) /\ seenAgo[r] >= Aw) =>
      TimingPeerStopped(r, p)

(* BRIDGE 2 -- CONJECTURAL, preservation not closed.
   With high fresh silence over an empty peer population, a peer whose
   two-period warmup is complete cannot simultaneously have a fresh
   liveness credit. Empty is the SAVED population, not current Held.
   This is the unresolved empty-population/late-credit branch of claim 8.
   NetBeat resets the reader. DiskBeat after the saved scan, a later
   holder acquisition, and EnclOff around that credit need a historical
   argument; do not infer this assertion from the empty set itself. *)
TimingEmptyCredit ==
  \A r \in Heads :
    (Agent(r) /\ Fresh(r) /\ seenAgo[r] >= Aw
     /\ timingPass[r].held = {} /\ quiet[Peer(r)] = 0) =>
      ~Alive(Peer(r))

(* BRIDGE 3 -- CONJECTURAL, preservation not closed.
   A cold reader may CLAIM before it can gain a copy. The two-period gain
   guard on r therefore cannot be used to prove the claim about a gain
   by q. This is the complementary cold-reader branch of that argument.
   Especially check Unhang with a preserved pass and frozen high count,
   then Scan without a sign, and a late DiskBeat by q. A failed proof here
   is not automatically a protocol violation: this bridge is stronger
   than SilentClaimExcludesImmediateGain (it omits ClaimSilentG and the
   three gain guards). If false, weaken to the actual guarded obligation
   using reservation/read-back/record facts, not an arbitrary +1 slack. *)
TimingColdReader ==
  \A r \in Heads :
    (Agent(r) /\ Fresh(r) /\ seenAgo[r] >= Aw
     /\ quiet[r] > 0 /\ quiet[Peer(r)] = 0) => ~Alive(Peer(r))

(* A DERIVED release fact, useful to separate the record proof from time.
   For an unspent released take, GiverWaitsForTaker excludes a newer giver
   copy; VersionOnce excludes equality with lastRel; GiverStopped makes
   an older copy suspended/address-down/job-free. NoForeignCopy makes
   every imported peer copy an own Copy for this reasoning. If there is
   no Copy, there is no imported copy or job at all.
   This proof uses the rest of IndInv in the SAME state, not a silent
   assumption that Release exported a suspended pool. *)
TimingUnspentRelease ==
  \A r \in Heads, p \in Pools :
    (tk[r][p] \in {"claimed", "imported"}
     /\ ~tkWait[r][p] /\ p \notin lost[r]) => TimingPeerStopped(r, p)

(* BRIDGE 4 -- CONJECTURAL, copy/record closure rather than clock algebra.
   lost is the history of actual loss; tkWait is what the taker learned.
   They need not change together. An ImportG with ~tkWait and lost cannot
   simply use TimingUnspentRelease. ReheldReleaseSpent covers ALL members
   held again, whereas ReadAll permits a subset and stale reads after an
   enclosure loss. This residual branch needs its own exclusion proof. *)
TimingSpentReleaseImport ==
  \A r \in Heads, p \in Pools :
    (ImportG(r, p) /\ tk[r][p] = "claimed"
     /\ ~tkWait[r][p] /\ p \in lost[r]) => TimingPeerStopped(r, p)

(* BRIDGE 5 -- CONJECTURAL, copy/record closure rather than clock algebra.
   Clear creates a live copy from a suspended one without Alive in its
   guard. A proof only about imports and raises misses it. If both copies
   exist, TwoCopiesOneStopped identifies a stopped copy, but does not by
   itself forbid clearing precisely that copy. Need the release/version
   and reservation/read-back facts to exclude the conflicting ClearG. *)
TimingClearCopy ==
  \A r \in Heads, p \in Pools : ClearG(r, p) => TimingPeerStopped(r, p)

TimingBridgeCandidates ==
  /\ TimingDeadlineCopy /\ TimingEmptyCredit /\ TimingColdReader
  /\ TimingSpentReleaseImport /\ TimingClearCopy

TimingFacts ==
  /\ TimingLocalFacts
  /\ TimingUnspentRelease
  /\ TimingBridgeCandidates

(*
ACTION AUDIT FOR THE BRIDGES -- precise remaining work, not a proof claim

D = DeadlineCopy, E = EmptyCredit, C = ColdReader,
R = SpentReleaseImport, K = ClearCopy, U = derived UnspentRelease.
For U, preservation is relative to the listed record facts: whenever
those facts hold in the post-state, U follows by the same state proof.
Their own inductiveness is a separate part of MC_apa's unfinished proof.

Tick: E/C lose Fresh, so are vacuous. D loses Fresh too, but establishes
  the counts used by the NEXT Scan; the pre-increment obligation stated
  above remains essential. R loses ReadAll (rb clears), K likewise.
  The missing link must be retained in an additional invariant across
  this vacuous post-state; asserting D alone cannot do that.
NetBeat: D/E/C lose high silence. R/K may become enabled by a merged
  owner record or renewed liveness; their peer-copy exclusion still needs
  record closure. U uses the merged record/cgen/lastRel facts.
DiskBeat(q): D's conclusion does not change, but the action can make E/C
  false by renewing q after r's pass: OPEN. It can enable R via Alive and
  can change a later record delivery; K itself is unaffected by blk/age.
Scan(r): can enable D/E/C by making Fresh true at a retained high count:
  OPEN. Signing scans reset and discharge them. It can also merge a
  record enabling R/K: OPEN record closure. The saved-input facts prevent
  treating a baseline consumption as a sign in any of these cases.
Pre, ReTake, ReclaimMissing: D/E/C's counts, passes, ages and copies stay;
  their immediate assertions stay. New marks must support the next Scan
  and next Tick obligations, not a fictitious present receipt. Their
  changes to reachability of writes/reservations and tkWait can enable
  K or remove R's antecedent; OPEN read-back/copy closure for new K.
EnclOff(TRUE/FALSE), EnclOn: D/E/C immediate assertions stay, including
  saved held. R/K can change through Reached, ReadAll or CanWrite; OPEN.
  FALSE also changes lost through LostNext without necessarily tkWait:
  exactly the residual R case, not a released-take no-wait proof.
Crash, WatchdogReset: removing a peer copy helps D/R/K; crashing r removes
  its guards. E/C use Agent(r); crashing q changes neither its old age
  nor quiet. U remains a record consequence. No new gain is introduced.
Restart(q): resetting q's age could matter to E/C, but quiet[q]=2 makes
  their antecedents false. Restart(r) resets its count and Fresh. Both
  restart with no copies (DownHoldsNothing), helping D/R/K; own-side
  guards with old jobs or suspended copies are disabled.
Hang(r): removes reader/gain Agent guards. Hang(q) does not remove its
  copy and does not stop time for aliveAgo; do not score it as expired.
  It can turn tkWait on, removing R; K only loses Agent where applicable.
Unhang(r): E/C may acquire an Agent antecedent with the OLD Fresh/count:
  OPEN cold-reader case. D is disabled by quiet[r]=2. Unhang(q) sets its
  quiet to 2, disabling E/C and its gains, without removing its copies.
PathCut, PathHeal: D/E/C immediate predicates stay, since the pass is
  saved. R/K can be enabled or disabled through ReadAll/CanWrite; OPEN
  reservation/copy closure. A changed current path is not a new pass.
DriveDie: disabled here; no extension of the bridges is claimed.
NetCut, NetHeal: D/E/C immediate predicates stay. OwnOK can change for
  own-pool operations, but R is a claimed take and K lacks OwnOK. Future
  ReTake/ReclaimMissing must be considered as separate steps.
StopNotAlive, KeyGone: only remove addresses, helping D/R/K; E/C stay.
Export: removes a copy; all peer exclusions improve, E/C stay.
Suspend: can make a peer harmless to D/R/K, but also enables its ClearG;
  that new K instance needs the record/read-back exclusion: OPEN.
Clear: a stopped peer can become live, potentially breaking D or another
  head's R/K; K's own pre-state exclusion protects existing competing
  copies, but not every future guard. OPEN mutual closure. E/C unchanged.
Resume: adds an address to a live copy. D/R/K already exclude that copy
  or require it suspended, so their pre-state conclusions prevent a
  conflicting ResumeG. E/C unaffected.
Reclaim: may change which future K/R is enabled by an owner record;
  OPEN record closure. Does not change D/E/C's immediate predicates.
Release: exports or leaves a suspended/address-down copy, helping D/R/K;
  raises lastRel and establishes the giver side of U. Does not renew
  liveness. FinishRelease only removes an address (disabled here anyway).
Answer, GuestOut, Evict: D/E/C stay. Registrant changes can enable K's
  CanWrite conjunct or affect a later read-back; OPEN R/K closure. In
  particular, GuestExcludesCopy is part of that argument, not a timing
  credit attributed to Answer.
ClaimSilent, TakeReleased, ServeOwn: D/E/C stay; new attempts may enable
  R only after the appropriate reads/credit. R must use cgen and the
  actual lost/tkWait relation, not just the record's owner field.
Reg, ReReg, ReadBack: D/E/C stay. Reg/ReReg invalidate reads; ReadBack
  can ENABLE R/K. OPEN: exclusion must be true before this last read,
  including a missed member and a later enclosure reset. ReadBack can
  spend a release, removing R, but need not observe every historical loss.
Import: adds a job and is therefore a possible new violation of D/R/K
  for the peer. Its three branches are OwnOK, D, and U/R; those protect
  existing conflicting copies. Closure against pending decision guards
  is OPEN. Import must be treated as a gain, not deferred to ImportDone.
ImportDone: moves pend to imported; JobNotAlsoImported makes it a transfer
  of a live copy, not a new independent one. D/R/K prohibit a peer job
  already, so the action cannot create a new violation of their fixed
  conclusions. Its own gain-guard instances need ordinary record closure.
ImportFail: removes a job; helps exclusions. It does not reset any clock.
Raise: already has an imported nonsuspended copy; analogous to Resume
  for peer exclusions. Clearing tk/took removes some R/U antecedents.
Abandon: leaves queued jobs in place. Do not infer peer-copy absence from
  an idle attempt. E/C/D immediate predicates stay; R loses the abandoned
  attempt; any newly enabled K still needs the record facts.
ForeignImport: disabled. Allowing it defeats this proof's no-foreign-copy
  premise; this draft supplies no argument for the section-21 windows.

Consequently the honest next proof task is to strengthen the empty-held
and frozen-reader history across Tick, and to close R/K with record and
read-back facts. This file records those obligations rather than hiding
them in an unproved assertion that Pending is a delivered round.
*)

(*
HOW THE CANDIDATE WOULD SUPPLY THE REQUESTED CLAIMS

LocalExpiry:
  Init has age 0. Tick explicitly bounds imported/jobs and addresses;
  NetBeat/credited DiskBeat only decrease age. Restart has no old copies.
  Import requires Alive and creates a job at age 0; ImportDone transfers
  that existing watchdog-covered job to a copy. Raise/Resume require
  Alive. Clear changes suspension, not the imported watchdog obligation.
  All other actions preserve age or remove holds. ForeignImport is out.
  Thus this claim needs no cross-head lag inequality in this scope.

GainNeedsTwoPeriods and FirstPreemptStillSilent:
  Direct guard consequences with NoQuiet/NoAddrWait/NoDriveWait false.
  Every state, and therefore every action, satisfies them. Do not confuse
  this syntactic first-preempt claim with proof that the other head died.

SilentClaimExcludesImmediateGain:
  ClaimSilentG supplies Agent and Fresh. At count >=3, if quiet[r]>0 use
  C. Otherwise F with quiet[q]=0 gives an empty saved population; use E.
  Both give ~Alive(q), contradicting ImportG/RaiseG/ResumeG with mutants
  off. This implication is exact; preservation of E/C is still OPEN.

OneLiveCopy / TwoCopiesOneStopped:
  For Import, own mode uses OwnOK. A waiting claimed take uses D (its
  guard supplies Fresh, count>=Aw and quiet=0). A no-wait claimed take
  uses U if ~lost, R otherwise. The new job is live and its peer, if
  imported at all, is suspended/address-down with no job. ImportDone
  transfers an existing live job; ImportFail/Export/Crash only remove.
  Clear uses K; Release either removes a copy or leaves it stopped.
  Raise/Resume cannot raise the address of a suspended copy. Other
  actions do not create copies or remove suspension. This enumerates all
  ways the two copy invariants could be falsified, without treating
  ImportDone as requiring a running agent or a new warmup.

RunnableJobHasNoOtherWriter:
  ImportDoneG implies a pending (live) copy. A writable peer is live too,
  contradicting OneLiveCopy. No independent real-time claim is needed.

AddressCanRiseAlone:
  RaiseG with TakenImported, or ResumeG directly, supplies an imported,
  nonsuspended local copy. If the peer has an address, AddrImported gives
  a second copy. TwoCopiesOneStopped then forces the peer to be the
  suspended/address-down one, a contradiction.

ReleaseStillCoversFence:
  Its unspent/no-wait hypothesis supplies U. U directly excludes the
  giver's address, regardless of which Reg/Pre/Raise guard is enabled.

NoDualWriter:
  Writable implies imported and nonsuspended, hence Live; OneLiveCopy
  excludes the pair. Reservation details enter the preservation proof
  of the copy invariants, not this final implication.
NoDualAddress:
  AddrImported gives two copies if both addresses are up;
  TwoCopiesOneStopped forces one address down. Using OneLiveCopy alone
  would overlook that a suspended copy can temporarily retain an address.

These are sufficiency arguments for TimingFacts plus the rest of IndInv,
not evidence that all five bridge candidates are reachable invariants.
*)
