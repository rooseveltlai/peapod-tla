----------------------------- MODULE SharedDisk -----------------------------
(***************************************************************************)
(* Shared storage: two heads on one enclosure of dual-ported drives.       *)
(* docs/shared-storage-protocol.md, part 2 (sections 8 to 18).             *)
(*                                                                         *)
(* No witness. Each drive keeps SCSI-3 persistent reservations of type     *)
(* Write Exclusive, Registrants Only: while a reservation is held, a head  *)
(* may write the drive only if its key is registered; an unreserved drive  *)
(* takes writes from anyone. PREEMPT AND ABORT (Pre) needs the caller's    *)
(* own key registered, and leaves the caller as the only registrant and    *)
(* the holder.                                                             *)
(*                                                                         *)
(* A head sees its peer three ways: network heartbeats (one link stands    *)
(* for both networks: what matters is silence on both) and the peer's     *)
(* disk heartbeat. Each head has its own slot on each drive (10.2): it     *)
(* writes its slot on every drive it holds (DiskBeat), and the write       *)
(* lands where it can write. Writing and reading are separate steps. The  *)
(* reader keeps, per drive, whether the peer's slot changed since it last *)
(* read that drive (unseen); a read (Scan) of a changed slot is a sign of *)
(* life, whenever it happens: after a gap, after a path heals, after the  *)
(* drive changed holder. A preempt does not erase the old head's slot. A  *)
(* drive the peer newly reserved is a sign of life too (only a running    *)
(* agent reserves), seen at the reader's next pass.                       *)
(* Paths are per drive: a head may reach some drives and not others.       *)
(*                                                                         *)
(* seenAgo[h][p] counts how long h has seen no sign of its peer on pool   *)
(* p; it advances only while h's pass covered p: read every drive of the  *)
(* newest-data list h holds for p (10.4, 10.7; review of 2026-12-11, K2).  *)
(* A sign of life on any drive resets every pool's count.                 *)
(* A step that rests on silence (a claim, the drive wait, raising the     *)
(* address) is taken only on a pass made in the same tick (Fresh, 10.4): *)
(* up to a tick old, it may miss a write made after it. aliveAgo[h]       *)
(* counts how long since h last showed it was alive: on every pool it     *)
(* writes for, its disk heartbeat landed on a set drive of every          *)
(* newest-data list its peer may hold, or the peer answered a network     *)
(* heartbeat (10.5, 10.7).                                               *)
(*                                                                         *)
(* Time is discrete and relative (counters that Tick moves, capped).     *)
(* Clocks are exact; rate error is argued in the protocol.               *)
(* Each tick, every running agent holding drives writes its round, and    *)
(* every running agent makes a pass, before time passes (a slow agent is  *)
(* a hang, a fault; a hang makes a planned move's take wait as a         *)
(* takeover by silence does, 11.6). A                                     *)
(* head serving any pool must have dropped its addresses by L + S after   *)
(* its last sign of life, or by L + W if its agent hangs (its watchdog):   *)
(* Tick refuses to pass that point, which models the guarantee.            *)
(*                                                                         *)
(* A pool is suspended on a head (Suspend) at some moment while none of  *)
(* its members takes that head's writes, or never: ZFS notices only when *)
(* the pool next writes, and an idle pool may not write. Once suspended, *)
(* it stays so until cleared (zpool clear), even if the drives take      *)
(* writes again. An export writes, so it needs a member that takes this   *)
(* head's writes.                                                          *)
(*                                                                         *)
(* An import through TrueNAS is a job: queued by the agent (Import), run  *)
(* by the middleware later (ImportDone), whether or not the agent still   *)
(* runs, or failed for certain (ImportFail). A head's restart ends it. A  *)
(* queued job counts as an imported pool for the watchdog (10.5), and     *)
(* while it is queued the head registers and preempts nothing on that     *)
(* pool's drives (11.6). A starting agent uses no move's shortcut: that   *)
(* needs its peer's answer (12.1, 15.2).                                   *)
(*                                                                         *)
(* Records: each head's record holds, per pool, the owner and a           *)
(* generation <<n, by>> (n first, then the claiming head), so entries     *)
(* from two heads never tie (18.2). Every change of owner is a new        *)
(* generation, and every one is a claim: a takeover's, a planned move's  *)
(* receiver's (MoveClaim, 12.1), a take on the word's (9.5). The giver of *)
(* a move lets go by the merge (18.3). Since 2026-12-22 there is no       *)
(* release and no giver's bar (S1). A disk heartbeat                       *)
(* carries the writer's record as of that write (blk), read by the peer   *)
(* at its next read of a changed slot.                                     *)
(*                                                                         *)
(* Guest keys (13.2): with the networks down, a head writes its slot on  *)
(* a drive its peer holds through a guest key (Answer: an acknowledgement *)
(* or a rotation visit), and the key is removed by either head (GuestOut, *)
(* Evict). A guest writes only with no copy and no job of that pool.      *)
(* Moves start at any moment (Move: the receiver's claim), which covers   *)
(* every trigger; a reboot Peapod orders (a refused or hung export, 12.2) *)
(* is a Crash. A block carries the head's own claims, so a giver may      *)
(* learn a move's claim from the receiver's blocks (witness MC_wm_block). *)
(*                                                                         *)
(* Faults, bounded by MaxFaults: crash, agent hang, network cut, a head's *)
(* path cut (to any set of drives), enclosure power loss (reservations    *)
(* kept, or lost on drives outside Persist: 8.6), and an import by        *)
(* TrueNAS itself on a head (a person's Import, or a boot import), which  *)
(* succeeds only if every member takes that head's writes.                 *)
(*                                                                         *)
(* Mutants (each FALSE in the protocol):                                   *)
(*   IdleRegistered:   the idle head's key is registered too (8.3);        *)
(*   NoReadBack:       a takeover imports without reading every member    *)
(*                     back (8.4; also a member missed by kernel name, 8.5);*)
(*   KeepServing:      a head whose key is gone keeps serving (9.3);       *)
(*   CountFailedReads: silence counts while the drives cannot be read,    *)
(*                     and steps are taken without a fresh pass (10.4);   *)
(*   StaleSilence:     a step that rests on silence is taken without a    *)
(*                     fresh pass (10.4, 11.1);                            *)
(*   NoQuiet:          a head not visible in the last two ticks gains a  *)
(*                     copy or an address at once (10.4);                  *)
(*   AnyDrive:         a disk heartbeat on any one drive keeps a head      *)
(*                     alive, and reading any one of the peer's drives    *)
(*                     counts silence (10.3, 10.5);                        *)
(*   NoLiveness:       a serving head keeps serving when not alive, and   *)
(*                     its watchdog does not stop it (10.5);              *)
(*   PendBlind:        the watchdog ignores a queued import job (10.5);   *)
(*   NoAddrWait:       a takeover raises the address, and touches the     *)
(*                     drives, without waiting for the old head's          *)
(*                     deadline (11.2, 11.3);                              *)
(*   NoDriveWait:      a takeover touches drives that may forget their     *)
(*                     reservations before the old head's deadline (11.2); *)
(*   PeerFirst:        retired 2026-12-22 with the release (S1);          *)
(*   GuestAny:         a head writes as a guest while it has a copy or a  *)
(*                     job of that pool (13.2);                            *)
(*   ClearLoose:       unused since 2026-12-21 (a suspended pool is never *)
(*                     cleared, 14.3); kept so the configurations parse;  *)
(*   KeepStrayKeys:    a key registered by a takeover that never finished *)
(*                     stays on the drives (8.8);                          *)
(*   TakeBack:         retired 2026-12-22 with the giver's bar (S1);       *)
(*   OwnPreempts:      serving its own pool after a merge, a head preempts *)
(*                     the peer's key on the record's word (9.5);          *)
(*   OwnList:          route (a) of a taker reads the drives of the newest *)
(*                     list it holds, its own included (10.7);             *)
(*   StaleOwn:         it serves its own pool without the peer's fresh     *)
(*                     report that the peer does not hold it (15.2);       *)
(*   LapseGoesOn:      a takeover that has preempted a member goes on      *)
(*                     after its head stopped being alive (11.2);          *)
(*   PartialPass:      a read-back made before the head's later register   *)
(*                     or preempt on another member still counts (11.2);   *)
(*   MissingNoWait:    a takeover by silence of a pool with a member it    *)
(*                     cannot reach goes on without waiting for the old    *)
(*                     head's deadline (11.2, step 2);                     *)
(*   LateMissNoWait:   the wait is owed only where the take started: a     *)
(*                     member lost after its first preempt does not make   *)
(*                     the import wait (11.2, step 6; review of 2026-12-09, *)
(*                     G1).                                                 *)
(* Not a mutant: AcceptedWindow (2026-12-11, review H4) lets a run enter   *)
(* the window section 21 accepts for a person's Import, in either order;  *)
(* every safety configuration leaves it FALSE, and MC_shared_window shows *)
(* the two writers the warning is about.                                  *)
(***************************************************************************)
EXTENDS Integers, FiniteSets, TLC

CONSTANTS
  \* the two members of pool p1 (TLC: model values, so it may swap them, SYMMETRY Sym; Apalache: strings)
  \* @type: Set(Str);
  P1,
  \* silence timeout
  \* @type: Int;
  H,
  \* liveness window
  \* @type: Int;
  L,
  \* stop budget
  \* @type: Int;
  S,
  \* watchdog
  \* @type: Int;
  W,
  \* FALSE: p1 on A; TRUE: also p2 on B
  \* @type: Bool;
  TwoPools,
  \* drives that keep reservations through a power loss (8.6)
  \* @type: Set(Str);
  Persist,
  \* @type: Int;
  MaxGen,
  \* @type: Int;
  MaxFaults,
  \* @type: Bool;
  IdleRegistered,
  \* @type: Bool;
  NoReadBack,
  \* @type: Bool;
  KeepServing,
  \* @type: Bool;
  CountFailedReads,
  \* @type: Bool;
  StaleSilence,
  \* @type: Bool;
  AnyDrive,
  \* @type: Bool;
  NoLiveness,
  \* @type: Bool;
  PendBlind,
  \* @type: Bool;
  NoAddrWait,
  \* @type: Bool;
  NoDriveWait,
  \* @type: Bool;
  PeerFirst,   \* retired 2026-12-22 with the release (S1); kept so the configurations parse
  \* @type: Bool;
  GuestAny,
  \* @type: Bool;
  ClearLoose,
  \* @type: Bool;
  KeepStrayKeys,
  \* @type: Bool;
  TakeBack,    \* retired 2026-12-22 with the giver's ban (S1); kept so the configurations parse
  \* @type: Bool;
  NoNetMerge,  \* witness only (review 33, AI6): the network heartbeat merges no record, so a claim reaches the peer by its blocks alone
  \* @type: Bool;
  OwnPreempts,
  \* @type: Bool;
  \* @type: Bool;
  OwnList,
  \* @type: Bool;
  StaleOwn,
  \* @type: Bool;
  NoQuiet,
  \* @type: Bool;
  LapseGoesOn,
  \* @type: Bool;
  PartialPass,
  \* a drive may die: unreachable to both heads, one fault (2026-12-09)
  \* @type: Bool;
  DeadDrive,
  \* drives dead from the start, counted as no fault (2026-12-09)
  \* @type: Set(Str);
  StartDead,
  \* @type: Bool;
  MissingNoWait,
  \* @type: Bool;
  LateMissNoWait,
  \* @type: Bool;
  AcceptedWindow,
  \* the kinds of fault a run may use (2026-12-09), a subset of AllFaultKinds: at MaxFaults = 1 a run per kind covers, together, exactly what one run with them all covers (section 20)
  \* @type: Set(Str);
  FaultKinds,
  \* broadcast and the floor (10.8; the user's decision of 2026-12-13): a round that lands on half the drives (rounded up) publishes its lists, and every take reads a strict majority at its claim and before its first acquisition
  \* @type: Bool;
  Broadcast,
  \* mutant: with Broadcast, takes skip the strict-majority sweep
  \* @type: Bool;
  NoFreshMajority,
  \* scenario runs (the user's decision, 2026-12-15): the first step is this event, a fault of A's (or of the shelf), counted among MaxFaults; "none" for ordinary runs
  \* @type: Str;
  Scenario,
  \* scenario runs: at most this many rounds after the event (0: no limit)
  \* @type: Int;
  MaxTicks,
  \* scenario runs: at most one disk heartbeat (OneBeat) and one scan (OneScan) per head per round; FALSE in ordinary runs
  \* @type: Bool;
  OneBeat,
  \* @type: Bool;
  OneScan,
  \* the shelf's power loss: TRUE, reservations kept; FALSE, lost (scenario runs: {FALSE}, the user's decision of 2026-12-16)
  \* @type: Set(Bool);
  EnclKeeps,
  \* the heads whose path to drives can be cut (scenario runs may narrow it; Heads in ordinary runs)
  \* @type: Set(Str);
  PathHeads,
  \* scenario runs: the rounds after the event in which a live fault may strike ({} = any round)
  \* @type: Set(Int);
  FaultRounds,
  \* settle runs: a round ends only when no head has a protocol step left (no idling)
  \* @type: Bool;
  Eager

Heads == {"a", "b"}
AllFaultKinds == {"crash", "hang", "net", "path", "die", "encl", "import"}
None == "none"
Peer(h) == IF h = "a" THEN "b" ELSE "a"
Rank(h) == IF h = "a" THEN 0 ELSE 1
Pools == IF TwoPools THEN {"p1", "p2"} ELSE {"p1"}
Mem(p) == IF p = "p1" THEN P1 ELSE {"d3"}
Drives == UNION {Mem(p) : p \in Pools}
PoolOf(d) == IF d \in P1 THEN "p1" ELSE "p2"
InitOwner(p) == IF p = "p1" THEN "a" ELSE "b"
DriveOwner(d) == IF d \in P1 THEN "a" ELSE "b"
(* p1's two members play the same part wherever both keep reservations   *)
(* or neither does: every configuration but the mixed one checks one of  *)
(* each pair of mirror-image states (review 3's suggestion).             *)
Sym == Permutations(P1)
Max(x, y) == IF x > y THEN x ELSE y
Min(x, y) == IF x < y THEN x ELSE y
Aw == L + Max(S, W) + 1             \* the address deadline (11.3): exact clocks, a one-tick margin
SeenCap == Max(H, Aw)
AliveCap == Max(L + Max(S, W) + 1, H)   \* Doomed (10.5) needs aliveAgo to reach H
(* Used by MC_apa.tla's older proof only (the rule before 2026-12-11).    *)
Maj(X, Y) == 2 * Cardinality(X) > Cardinality(Y)   \* X is more than half of Y
Half(X, Y) == 2 * Cardinality(X) >= Cardinality(Y)

(* Apalache's name for a record entry's type (2026-12-09).                *)
\* @typeAlias: entry = {n: Int, by: Str, owner: Str};
SharedDiskAliases == TRUE
Entry == [n : 0..MaxGen, by : Heads, owner : Heads]
\* @type: ($entry, $entry) => Bool;
(* A newest-data report (10.7): a version (the code: the pool's          *)
(* generation and a number rising with every list made for it, so one     *)
(* order across both heads), the list, and the head that made it.        *)
Rep == [v : Nat, w : SUBSET Drives, a : Heads \cup {None}]
NoRep == [v |-> 0, w |-> {}, a |-> None]
Newer(e, f) == e.n > f.n \/ (e.n = f.n /\ Rank(e.by) > Rank(f.by))
\* @type: (Str -> $entry, Str -> $entry) => (Str -> $entry);
(* Which of two entries the merge keeps (18.2): the newer.               *)
Wins(e, f) == Newer(e, f)
MergeRec(r, s) == [p \in Pools |-> IF Wins(s[p], r[p]) THEN s[p] ELSE r[p]]
InitRec == [p \in Pools |-> [n |-> 0, by |-> InitOwner(p), owner |-> InitOwner(p)]]

VARIABLES
  \* @type: Str -> Bool;
  up,
  \* @type: Str -> Bool;
  hung,
  \* @type: Bool;
  net,
  \* @type: Bool;
  encl,
  \* [Heads -> SUBSET Drives]: the drives each head reaches
  \* @type: Str -> Set(Str);
  path,
  \* [Drives -> SUBSET Heads]: registered keys
  \* @type: Str -> Set(Str);
  regs,
  \* [Drives -> Heads \cup {None}]: reservation holder
  \* @type: Str -> Str;
  resv,
  \* [Heads -> SUBSET Pools]: imported in the kernel
  \* @type: Str -> Set(Str);
  imported,
  \* [Heads -> SUBSET Pools]: an import job queued, not yet run
  \* @type: Str -> Set(Str);
  pend,
  \* [Heads -> SUBSET Pools]: suspended there
  \* @type: Str -> Set(Str);
  susp,
  \* [Heads -> SUBSET Pools]: address up, shares on
  \* @type: Str -> Set(Str);
  addr,
  \* [Heads -> [Pools -> Entry]]: on the head's own disk
  \* @type: Str -> (Str -> $entry);
  rec,
  \* [Heads -> [Pools -> Entry]]: the record in the head's last disk heartbeat
  \* @type: Str -> (Str -> $entry);
  blk,
  \* [Heads -> [Pools -> {"idle", "moving", "claimed", "own", "imported", "ownImported"}]]
  \* "moving": a planned move's claim recorded, waiting for the giver to let go (12.1, S1 of 2026-12-22)
  \* "own": serving its own pool after a merge; preempts the peer's key only on its fresh report (9.5)
  \* @type: Str -> (Str -> Str);
  tk,
  \* [Heads -> [Pools -> BOOLEAN]]: the address must wait (11.3)
  \* @type: Str -> (Str -> Bool);
  tkWait,
  \* [Heads -> BOOLEAN]: has merged with its peer since it started
  \* @type: Str -> Bool;
  met,
  \* [Heads -> [Pools -> 0..SeenCap]]: rounds h has counted its peer silent on each pool (10.4)
  \* @type: Str -> (Str -> Int);
  seenAgo,
  \* @type: Str -> Int;
  aliveAgo,
  \* [Heads -> [Drives -> BOOLEAN]]: the peer's slot changed since h last read it
  \* @type: Str -> (Str -> Bool);
  unseen,
  \* [Heads -> SUBSET Drives]: h's guest key, for one write of its slot (13.2)
  \* @type: Str -> Set(Str);
  guest,
  \* [Heads -> SUBSET Pools]: a copy TrueNAS imported by itself, still there
  \* @type: Str -> Set(Str);
  fcopy,
  \* [Heads -> BOOLEAN]: h has written its round this tick
  \* @type: Str -> Bool;
  beat,
  \* [Heads -> BOOLEAN]: h has made a pass this tick
  \* @type: Str -> Bool;
  scanned,
  \* [Heads -> BOOLEAN]: h was visible this tick (a network exchange, or a disk round that kept it alive by the drives)
  \* @type: Str -> Bool;
  shown,
  \* [Heads -> [Drives -> BOOLEAN]]: the drive's holder changed to the peer since h last read it
  \* @type: Str -> (Str -> Bool);
  moved,
  \* [Heads -> [Drives -> BOOLEAN]]: h has read the drive since its start, so a later read can show a change
  \* @type: Str -> (Str -> Bool);
  based,
  \* [Heads -> SUBSET Drives]: members h preempted in its current takeover (11.2, 13.3)
  \* @type: Str -> Set(Str);
  took,
  \* [Heads -> SUBSET Drives]: members h read back as its own alone, not yet relied on (8.4)
  \* @type: Str -> Set(Str);
  rb,
  \* [Heads -> SUBSET Pools]: history only: a member h took in this takeover was lost since
  \* @type: Str -> Set(Str);
  lost,
  \* [Heads -> SUBSET Pools]: a takeover that is over and only abandons: by silence, it saw a sign of life before its first preempt; or its head stopped being alive after one (11.2)
  \* @type: Str -> Set(Str);
  ended,
  \* [Heads -> SUBSET Pools]: the pools h's latest pass this tick covered (10.4, 10.7)
  \* @type: Str -> Set(Str);
  covered,
  \* [Heads -> SUBSET Drives]: members of a pool h imported without reaching them (2026-12-09)
  \* @type: Str -> Set(Str);
  miss,
  \* [Heads -> 0..2]: ticks left before h, back from a stall or a start, may gain anything
  \* @type: Str -> Int;
  quiet,
  \* @type: Int;
  faults,
  \* [Heads -> SUBSET Drives]: the peer's set drives h read at its last pass; read once more after they leave the set (10.7)
  \* @type: Str -> Set(Str);
  rset,
  \* [Heads -> [Drives -> BOOLEAN]]: h has read the peer's slot on the drive since its start: a baseline for blocks, apart from holders
  \* @type: Str -> (Str -> Bool);
  bbase,
  \* [Heads -> SUBSET Pools]: a takeover by h whose silence count reached the address deadline on a fresh pass: the old copy has expired (11.2)
  \* @type: Str -> Set(Str);
  expd,
  \* [Heads -> [Pools -> Rep]]: the newest report h holds per pool (11.2 step 2a, 10.7): its own, or the newest it received, by version; kept on its boot disk
  \* @type: Str -> (Str -> {v: Int, w: Set(Str), a: Str});
  rw,
  \* [Heads -> [Pools -> SUBSET Rep]]: the reports h made from the one its peer last acknowledged on, on any path (10.7): those the peer may hold
  \* @type: Str -> (Str -> Set({v: Int, w: Set(Str), a: Str}));
  pubs,
  \* [Heads -> [Pools -> Rep]]: the newest report h received from its peer, written by the peer, and acknowledged (NoRep for none; 10.7, route (a)); kept on its boot disk
  \* @type: Str -> (Str -> {v: Int, w: Set(Str), a: Str});
  rcv,
  \* [Heads -> [Drives -> Int]]: h's acknowledgement slot on the drive: the version of the peer's report it held when it last wrote there (a guest key, 13.2)
  \* @type: Str -> (Str -> Int);
  ackw,
  \* [Pools -> Int]: the newest report version made for the pool (the code: generation and a rising number)
  \* @type: Str -> Int;
  pv,
  \* [Heads -> [Pools -> 0..2]]: periods in a row in which h was visible while writing for the pool (10.4, 11.2 step 6; review 6, M1)
  \* @type: Str -> (Str -> Int);
  wsince,
  \* [Heads -> [Pools -> Nat]]: the version through which h no longer uses the peer's lists for route (a), kept on its boot disk (10.7; review 7, N1)
  \* @type: Str -> (Str -> Int);
  cut,
  \* [Heads -> SUBSET Pools]: the pools this period's rounds or network exchange earned for h (10.4; review 7, N2)
  \* @type: Str -> Set(Str);
  ep,
  \* [Heads -> SUBSET Pools]: a duty to dispose, kept on h's boot disk: an attempt that lost its reason while a job was queued or a copy open; history, set by DispNext (review 10, Q6)
  \* @type: Str -> Set(Str);
  disp,
  \* [Heads -> SUBSET Pools]: h holds p by a takeover by silence (read by AbandonWhy since review 29, AE7, else history for the witnesses), from its claim until it next goes idle without an address (review 10, Q12)
  \* @type: Str -> Set(Str);
  bySil,
  \* [Heads -> [Drives -> [Pools -> Rep]]]: the reports in h's block as last written on the drive (NoRep for none; review 6, M5, M11)
  \* @type: Str -> (Str -> (Str -> {v: Int, w: Set(Str), a: Str}));
  bwd,
  \* scenario runs: the starting event has happened (TRUE from the start when Scenario = "none")
  \* @type: Bool;
  ev,
  \* scenario runs: rounds since the event (stays 0 when MaxTicks = 0)
  \* @type: Int;
  tcount,
  \* scenario runs, history for the witnesses only: B's stage on p1 when the live fault struck ("none" before; "served" if B already served p1)
  \* @type: Str;
  stage2,
  \* scenario runs, history for the settle check only: the round of the last fault or repair
  \* @type: Int;
  calm,
  \* 18.6: the heads whose boot disk cannot be written (full, read-only, failing)
  \* @type: Set(Str);
  bootBad,
  \* [Drives -> 0..MaxGen]: the generation carried by the reservation holder's
  \* key (decision 38, 2026-12-13); meaningless where resv is None
  \* @type: Str -> Int;
  kg,
  \* [Heads -> BOOLEAN]: h stopped petting for good (10.5: not alive for H
  \* while it held a pool); cleared only by the host going down (review 22, H6)
  \* @type: Str -> Bool;
  doom,
  \* [Heads -> BOOLEAN]: h's agent process restarted over a steady hold and
  \* has not yet been alive by a sign of its own (10.5, 2026-12-22): it is
  \* not stopped for not being alive, and its old countdown bounds it
  \* @type: Str -> Bool;
  fresh,
  \* history for the witnesses only: 0, or 1 + the rounds since h's agent
  \* was restarted over a steady hold, its addresses up throughout
  \* @type: Str -> Int;
  kept

vars == <<up, hung, net, encl, path, regs, resv, kg, imported, pend, susp, addr, rec, blk,
          tk, tkWait, met, seenAgo, aliveAgo, unseen, guest, fcopy, beat, scanned, quiet, shown, moved, covered, based, took, rb, lost, ended, miss, faults, rset, bbase, expd, rw, pubs, bwd, rcv, ackw, pv, wsince, cut, ep, disp, bySil, ev, tcount, stage2, calm, bootBad, kg, doom, fresh, kept>>

\* @type: (Str, Str, Str -> Bool, Str -> Set(Str), Bool, Str -> Set(Str), Str -> Str) => Bool;
CW(h, d, up_, path_, encl_, regs_, resv_) ==
  up_[h] /\ d \in path_[h] /\ encl_ /\ (resv_[d] = None \/ h \in regs_[d])
CanWrite(h, d) == CW(h, d, up, path, encl, regs, resv)
Writable(h, p) == p \in imported[h] /\ p \notin susp[h] /\ \E d \in Mem(p) : CanWrite(h, d)
(* 10.5 (the user's decision, 2026-12-21): a head not alive for H while  *)
(* it holds a pool stops petting for good and awaits its watchdog: its    *)
(* agent takes no more steps, even if it would be alive again. The model's *)
(* clocks are exact, so H stands for 10.5's shortened H.                    *)
(* C4 (the user's decision, 2026-12-21): not alive for L while it holds  *)
(* a pool, it stops for good; no shorter pause is resumed. C2 (the same    *)
(* day): a pool ZFS suspended stops its head for good at once, and the   *)
(* watchdog reboots it; its peer takes its pools by silence.              *)
(* A process restarted over a steady hold (AgentRestart) is not stopped  *)
(* for the old process's silence: it pets once alive by its own signs, and *)
(* the old countdown resets the host if that does not come in time.      *)
Doomed(h) == \/ ~NoLiveness /\ ~fresh[h] /\ aliveAgo[h] >= L /\ (imported[h] # {} \/ (~PendBlind /\ pend[h] # {}))
             \/ susp[h] # {}
Agent(h) == up[h] /\ ~hung[h] /\ ~doom[h] /\ ~Doomed(h)
(* Review 22, H6: the stop is for good, until the host goes down: a job   *)
(* that ends, or a new answer, after h reached H does not revive it.       *)
(* The restarted process is fresh until its first sign of its own, a     *)
(* landing that credits it or a network exchange (shown): from then on it *)
(* is any head. A stall keeps it fresh; its host going down ends it.      *)
DoomNext == /\ fresh' = [h \in Heads |-> fresh[h] /\ up'[h] /\ ~shown'[h]]
            /\ doom' = [h \in Heads |-> up'[h] /\ ~fresh'[h] /\ (doom[h] \/ Doomed(h))]
(* Witness history (review 32, AH8): rounds since a steady restart, the  *)
(* head up with an address throughout; t says whether this step is a tick. *)
KeptCap == L + W + 2
KeptNext(t) == kept' = [h \in Heads |-> IF up'[h] /\ addr'[h] # {} /\ kept[h] > 0
                                       THEN IF t THEN Min(kept[h] + 1, KeptCap) ELSE kept[h]
                                       ELSE 0]
(* 18.6: every gain starts with a boot-disk write (a claim, a job hold,  *)
(* a key change, a report of a new list, which is    *)
(* kept on the boot disk before it is sent), so a head whose boot disk    *)
(* cannot be written gains nothing; it keeps serving, beats with the      *)
(* last list it recorded, and lets go by the ordinary rules.              *)
BootOK(h) == h \notin bootBad
ReachD(h, d) == encl /\ d \in path[h]
ReachAny(h) == encl /\ path[h] # {}
ReachAll(h, p) == \A d \in Mem(p) : ReachD(h, d)
(* Section 21's window for a person's Import, in the order where the      *)
(* difference in reach comes after it (review of 2026-12-11, H4): with    *)
(* paths pth, a head holds a copy TrueNAS imported by itself and reaches  *)
(* a member of that pool its peer does not. ForeignImport leaves out the  *)
(* other order. A path that changes into this window is not modelled     *)
(* unless AcceptedWindow; other path faults, and other pools, are.        *)
ForeignWindow(pth) ==
  \E g \in Heads : \E p \in fcopy[g] : \E d \in Mem(p) : d \in pth[g] /\ d \notin pth[Peer(g)]
OnlyMine(h, p) == \A d \in Mem(p) : resv[d] = h /\ regs[d] = {h}
(* Every member read back as h's alone, each by its own read, which may  *)
(* be older than the step that relies on it (8.4; review 6, X2): the    *)
(* model never requires the reads to hold together at one moment, and   *)
(* never delivers a reset's notice.                                       *)
(* h has read back, as its own alone, every member of p it reaches, and  *)
(* ZFS can run p from those: for a mirror one member, for a single drive *)
(* that drive (2026-12-09: a member that cannot be reached, a dead drive *)
(* or a lost path, no longer blocks a takeover, a move or a resume).    *)
Reached(h, p) == {d \in Mem(p) : ReachD(h, d)}
ReadAll(h, p) == Reached(h, p) # {} /\ Reached(h, p) \subseteq rb[h]
(* The address (Raise) rests on the members this import was made from:   *)
(* one it was made without that has come back still carrying the        *)
(* peer's old key takes none of h's writes and waits for ReclaimMissing; *)
(* it does not hold the address back (9.2, 11.2; review of 2026-12-09,   *)
(* G3).                                                                   *)
Awaiting(h, p) == {d \in Mem(p) \cap miss[h] : resv[d] = Peer(h) /\ kg[d] < rec[h][p].n}   \* only an old key (review 23, I4)
ReadServe(h, p) == LET R == Reached(h, p) \ Awaiting(h, p)
                   IN R # {} /\ R \subseteq rb[h]
(* A register or preempt this head sends to a member voids its earlier   *)
(* reads of every member of the pool: the import and the address rest on *)
(* a pass made wholly after its last such command (11.2, steps 5 and 8;  *)
(* found by MC_shared_persist, 2026-12-09). Mutant PartialPass: only the *)
(* member commanded.                                                      *)
Cmd(p, d) == IF PartialPass THEN {d} ELSE Mem(p)
(* d was preempted by h in its current takeover and is no longer h's.     *)
Spent(h, d) == d \in took[h] /\ resv[d] # h
(* A fresh process (AgentRestart) is alive only by signs of its own: the  *)
(* age it inherited bounds the old countdown, never credits it (10.5).   *)
Alive(h) == aliveAgo[h] < L /\ ~fresh[h]
(* h reaches more than half the shelf, as the sweeps need (10.8).       *)
MajReach(h) == ~Broadcast \/ NoFreshMajority
               \/ 2 * Cardinality({d \in Drives : ReachD(h, d)}) > Cardinality(Drives)
(* The answer names the entry the peer holds (its generation, author and *)
(* owner; the model compares the whole entry); a step goes on only where  *)
(* it matches its own, else it merges first (9.5, 15.2; review 18, D6: an *)
(* unmerged own start preempted a drive of a pool the peer had just       *)
(* claimed again). The peer's address is down too: Suspend alone leaves   *)
(* it up (review 19, E7).                                                  *)
(* Serving its own pool without a takeover (or after a take on the word): *)
(* in contact, and the peer's fresh report says it does not hold the pool; *)
(* checked at every step. A suspended copy is a hold until its head's     *)
(* reboot (C2, 2026-12-21).                                                *)
(* The answer is journaled before it is sent (15.2): a peer whose boot    *)
(* disk cannot be written gives none (review 26, AB1).                     *)
OwnOK(h, p) == StaleOwn \/ (net /\ Agent(Peer(h)) /\ BootOK(Peer(h)) /\ p \notin imported[Peer(h)]
                                 /\ p \notin pend[Peer(h)] /\ p \notin addr[Peer(h)]
                                 /\ rec[Peer(h)][p] = rec[h][p])

(* Disk heartbeats (10.2 to 10.5, 10.7). h writes its slot on the set     *)
(* drives it holds of the pools it has a copy of, a job queued for, or is  *)
(* taking; it keeps h alive if, on each such pool, it lands on a set drive *)
(* of every newest-data list the peer may hold.                            *)
Held(h) == {d \in Drives : resv[d] = h}
(* Heartbeat sets are per pool (10.7): a pool of five drives or fewer     *)
(* uses all of them, so in the model every member. A dead drive stays in  *)
(* the set (10.7, since 2026-12-11, after review 4, K9).                  *)
SetOf(p) == Mem(p)
SetDrives == Drives
(* The reader's view: the peer's pools are those where it holds a set     *)
(* drive (10.3, 10.7).                                                     *)
HeldPools(h) == {p \in Pools : \E d \in SetOf(p) : resv[d] = h}
(* The writer's pools: where it holds a set drive and has a copy, a job   *)
(* or a takeover under way. A reservation left on a drive of a pool it no *)
(* longer has is not one (review of 2026-12-11, J4).                       *)
(* A pool it has a copy of or a job queued for counts even with no set   *)
(* drive held: it then cannot be alive on it (review of 2026-12-11, K7).  *)
(* A takeover counts from its first preempt: a head waiting to take a     *)
(* pool, before it has touched the peer's drives, is not judged on that   *)
(* pool, so the wait does not cost it its other pools (review 5, L11).    *)
(* Or with nothing to preempt: it already holds every member it reaches  *)
(* (a lone restarted owner, a pool all its own after a site restart):    *)
(* from then on it writes for the pool, and gains it only after two      *)
(* visible periods doing so (review 6, M1: visible on another pool, a    *)
(* head imported this one without a heartbeat on it).                    *)
WPools(h) == (imported[h] \cup pend[h])
               \cup {p \in HeldPools(h) : tk[h][p] # "idle"
                       /\ (took[h] \cap Mem(p) # {}
                           \/ {d \in Mem(p) : ReachD(h, d)} \subseteq {d \in Drives : resv[d] = h})}
(* The drives h writes its round on: the set drives it holds of the      *)
(* pools it writes for (10.7).                                             *)
WDrives(h) == {d \in Held(h) \cap SetDrives : PoolOf(d) \in WPools(h)}
Landed(h) == {d \in WDrives(h) : CanWrite(h, d)}
(* W, the newest-data list (11.2, step 2a): for a pool h has a copy of,   *)
(* the members its writes reach (ZFS's online members; a lost one leaves  *)
(* at once, as if a transaction group passed it by); otherwise, or with   *)
(* none, the list h holds (rw): its own last one, or the newest it        *)
(* received. A head's list per pool survives its restart (boot disk).     *)
(* A suspended pool commits nothing, so its list is frozen: a drive that   *)
(* comes back is not written until the pool is cleared (review 5, L6).    *)
NW(h, p) == LET Wr == {d \in Mem(p) : CanWrite(h, d)} IN
  IF p \in imported[h] \ susp[h] /\ Wr # {} THEN Wr ELSE rw[h][p].w
(* h has reported its current list for every pool it writes for: a round  *)
(* or a network heartbeat always carries the current one (Report).        *)
(* A head that opens a pool for writing makes a list of its own at once, *)
(* even with the members of one it holds (10.7; review 7, N1).           *)
OwnOpen(h, p) == p \in imported[h] \ susp[h] /\ \E d \in Mem(p) : CanWrite(h, d)
Stale(h, p) == NW(h, p) # rw[h][p].w \/ (OwnOpen(h, p) /\ rw[h][p].a # h)
Reported(h) == \A p \in WPools(h) : ~Stale(h, p)
(* What a take of p by h must reach (11.2 step 2a): every drive of the    *)
(* newest list it holds, its own or received (the stale-data rule). Two   *)
(* takers are kept apart by the silence they need (Covers), not by this.  *)
Req(h, p) == rw[h][p].w
(* Alive on p: its round landed on a set drive of every list the peer    *)
(* may hold as acknowledged (pubs) and of the one this round carries      *)
(* (10.7). Since review 7 (the user's decisions of 2026-12-12) there are  *)
(* no thresholds by set size: the taker's one fast route reads every set  *)
(* drive of its received list. The server heartbeat, which decides the     *)
(* slow cases, is checked in ServerBeat.tla.                               *)
AliveOn(h, p) ==
  \A e \in pubs[h][p] \cup {rw[h][p]} : e.v > 0 => e.w \cap SetOf(p) \cap Landed(h) # {}
(* A head's disk round counts (alive, visible) only if it is alive on     *)
(* every pool it writes for (10.5, 10.7). Mutant AnyDrive: any drive.     *)
Credit(h) == IF AnyDrive THEN Landed(h) # {}
             ELSE WPools(h) # {} /\ \A p \in WPools(h) : AliveOn(h, p)
(* The set drives of the peer's pools.                                     *)
PeerSet(r) == UNION {SetOf(p) : p \in HeldPools(Peer(r))}
(* r reads the peer's block on the sets of the peer's pools, and once more *)
(* on a drive that has left them since its last pass (rset): a round that *)
(* landed there just before it left, a preempt or a lost reservation,    *)
(* is still read (10.7; review of 2026-12-11, J1). Holders it reads on    *)
(* every drive it reaches (10.3).                                         *)
(* And on every drive of the lists r holds, whoever holds the drive: the  *)
(* comparison does not depend on a holder read (review 5, L4).            *)
(* Since 2026-12-12 every set drive it reaches: route (b) counts any.    *)
BlkR(r, d) == ReachD(r, d) /\ d \in SetDrives
(* r covers pool p (10.4, 10.7): it reaches every drive of the list it    *)
(* holds for p and has read each before (a first read sets the baseline, *)
(* argument W1), and the peer's block too on those the peer holds. A pool *)
(* with no list is not covered. Silence is counted per pool (10.4; review *)
(* of 2026-12-11, K2). Mutant AnyDrive keeps the older head-wide reading: *)
(* any drive the peer holds.                                               *)
(* Since review 7, by route (a) of 10.7 alone: every set drive of the    *)
(* list received from the peer (rcv; never its own list: review 5's      *)
(* split, where a head back with its own list must not take by it).       *)
ReadOK(r, d) == ReachD(r, d) /\ based[r][d] /\ bbase[r][d]
RouteList(r, p) == IF OwnList THEN rw[r][p].w ELSE rcv[r][p].w
(* The list is the peer's and the newest r holds (review 8, O9; review 9, *)
(* P3: equal, since receiving it makes it r's newest too); after r's open, *)
(* its own fresh report does not end the check of the peer's list the     *)
(* attempt was admitted on (review 9, P4; review 10, Q5).                  *)
RouteA(r, p) == /\ OwnList \/ (rcv[r][p].v > 0 /\ (rcv[r][p] = rw[r][p] \/ tk[r][p] = "imported"))
                /\ RouteList(r, p) \cap SetOf(p) # {}
                /\ \A d \in RouteList(r, p) \cap SetOf(p) : ReadOK(r, d)
Covers(r, p) ==
  LET q == Peer(r) IN
  encl /\ IF AnyDrive THEN \E d \in Held(q) \cap path[r] : bbase[r][d]
          ELSE RouteA(r, p)
(* r has read every changed slot and holder on the drives it reaches.     *)
ScanDone(r) == \A d \in Drives : ReachD(r, d) =>
                 /\ BlkR(r, d) => (~unseen[r][d] /\ bbase[r][d])
                 /\ ~moved[r][d] /\ based[r][d]
(* A sign of life: a changed slot or a new holder on a drive read before  *)
(* (argument W1); or a slot read at the last pass that has left the       *)
(* set drives (since 2026-12-12, any it read) and can no longer be read:   *)
(* a lost read never shows that                                           *)
(* nothing landed (review of 2026-12-11, J1).                              *)
Sign(r) ==
  \/ \E d \in Drives : ReachD(r, d) /\ ((BlkR(r, d) /\ bbase[r][d] /\ unseen[r][d])
                                       \/ (based[r][d] /\ moved[r][d]))
  \/ \E d \in rset[r] : ~ReachD(r, d)
(* r reads a block the peer wrote since r's last read: only that brings   *)
(* a record; a new holder alone is a sign but brings none (review 4, U3). *)
(* A first read of a drive (a baseline) brings the peer's record as a    *)
(* changed block does: evidence, though no sign of life (review 7, N5).  *)
BlockRead(r) == \E d \in Drives : BlkR(r, d) /\ (unseen[r][d] \/ ~bbase[r][d])
(* A step resting on silence on p needs a pass in this tick that covered  *)
(* p (10.4), and p still covered now: the step needs every drive of the   *)
(* list (11.2, step 2a). Mutants: CountFailedReads, StaleSilence.         *)
Fresh(r, p) == CountFailedReads \/ StaleSilence \/ (scanned[r] /\ p \in covered[r] /\ Covers(r, p))
(* The old head's deadline has run out since it was last seen, on a fresh *)
(* pass. The latch of J2 (expd) is no longer needed: a taker covers p by  *)
(* the drives of its list, which it holds after its preempts, not by the  *)
(* old head's (review of 2026-12-11, K1, K3).                             *)
Expired(h, p) == seenAgo[h][p] >= Aw /\ Fresh(h, p)
(* Or the peer answers on a network and reports holding no copy, job or  *)
(* address of p (decision 27): the old copy is gone, so the wait is met   *)
(* (11.2 steps 6 and 8; review 5, L3: a peer back and talking otherwise   *)
(* kept the address down for ever).                                       *)
ContactOK(h, p) == OwnOK(h, p) /\ p \notin addr[Peer(h)]
Waited(h, p) == Expired(h, p) \/ ContactOK(h, p)

(* h was visible this tick: a heartbeat exchange on the networks with a  *)
(* running peer, or a disk round that kept it alive by the drives        *)
(* (Credit: the landings a peer acting on silence must read; review 4,   *)
(* U1, U2); a guest answer does not count. A head not visible in a tick (stalled, starting, cut off from *)
(* the drives, or idle with the networks down) gains nothing (no import  *)
(* queued, no address, no pool resumed) until it has been visible for    *)
(* two ticks: its peer's next pass sees it before it holds anything      *)
(* (10.4; review 3, T1).                                                  *)
Visible(h) == shown[h]
Settled(h) == NoQuiet \/ quiet[h] = 0

TypeOK ==
  /\ path \in [Heads -> SUBSET Drives]
  /\ regs \in [Drives -> SUBSET Heads]
  /\ resv \in [Drives -> Heads \cup {None}]
  /\ imported \in [Heads -> SUBSET Pools] /\ susp \in [Heads -> SUBSET Pools]
  /\ pend \in [Heads -> SUBSET Pools] /\ fcopy \in [Heads -> SUBSET Pools]
  /\ addr \in [Heads -> SUBSET Pools]
  /\ rec \in [Heads -> [Pools -> Entry]] /\ blk \in [Heads -> [Pools -> Entry]]
  /\ tk \in [Heads -> [Pools -> {"idle", "moving", "claimed", "own", "imported", "ownImported"}]]
  /\ seenAgo \in [Heads -> [Pools -> 0..SeenCap]] /\ aliveAgo \in [Heads -> 0..AliveCap]
  /\ unseen \in [Heads -> [Drives -> BOOLEAN]]
  /\ guest \in [Heads -> SUBSET Drives]
  /\ beat \in [Heads -> BOOLEAN] /\ scanned \in [Heads -> BOOLEAN]
  /\ quiet \in [Heads -> 0..2] /\ shown \in [Heads -> BOOLEAN]
  /\ moved \in [Heads -> [Drives -> BOOLEAN]] /\ covered \in [Heads -> SUBSET Pools]
  /\ based \in [Heads -> [Drives -> BOOLEAN]] /\ took \in [Heads -> SUBSET Drives]
  /\ rb \in [Heads -> SUBSET Drives] /\ miss \in [Heads -> SUBSET Drives] /\ lost \in [Heads -> SUBSET Pools] /\ ended \in [Heads -> SUBSET Pools]
  /\ rset \in [Heads -> SUBSET Drives] /\ bbase \in [Heads -> [Drives -> BOOLEAN]]
  /\ expd \in [Heads -> SUBSET Pools]
  /\ rw \in [Heads -> [Pools -> Rep]] /\ bwd \in [Heads -> [Drives -> [Pools -> Rep]]]
  /\ pubs \in [Heads -> [Pools -> SUBSET Rep]]
  /\ rcv \in [Heads -> [Pools -> Rep]] /\ ackw \in [Heads -> [Drives -> Nat]]
  /\ pv \in [Pools -> Nat] /\ wsince \in [Heads -> [Pools -> 0..2]]
  /\ cut \in [Heads -> [Pools -> Nat]] /\ ep \in [Heads -> SUBSET Pools] /\ disp \in [Heads -> SUBSET Pools] /\ bySil \in [Heads -> SUBSET Pools]
  /\ kg \in [Drives -> 0..MaxGen] /\ doom \in [Heads -> BOOLEAN] /\ fresh \in [Heads -> BOOLEAN] /\ kept \in [Heads -> 0..KeptCap]

InitRep(p) == [v |-> 1, w |-> Mem(p) \ StartDead, a |-> InitOwner(p)]
Init ==
  /\ up = [h \in Heads |-> TRUE] /\ hung = [h \in Heads |-> FALSE]
  /\ net = TRUE /\ path = [h \in Heads |-> Drives \ StartDead] /\ encl = TRUE
  /\ regs = [d \in Drives |-> IF IdleRegistered THEN Heads ELSE {DriveOwner(d)}]
  /\ resv = [d \in Drives |-> DriveOwner(d)]
  /\ imported = [h \in Heads |-> {p \in Pools : InitOwner(p) = h}]
  /\ pend = [h \in Heads |-> {}]
  /\ susp = [h \in Heads |-> {}]
  /\ addr = imported
  /\ rec = [h \in Heads |-> InitRec]
  /\ blk = [h \in Heads |-> InitRec]
  /\ tk = [h \in Heads |-> [p \in Pools |-> "idle"]]
  /\ tkWait = [h \in Heads |-> [p \in Pools |-> FALSE]]
  /\ met = [h \in Heads |-> TRUE]
  /\ seenAgo = [h \in Heads |-> [p \in Pools |-> 0]] /\ aliveAgo = [h \in Heads |-> 0]
  /\ unseen = [h \in Heads |-> [d \in Drives |-> FALSE]]
  /\ guest = [h \in Heads |-> {}]
  /\ fcopy = [h \in Heads |-> {}]
  /\ beat = [h \in Heads |-> FALSE] /\ scanned = [h \in Heads |-> FALSE]
  /\ quiet = [h \in Heads |-> 0] /\ shown = [h \in Heads |-> FALSE]
  /\ moved = [h \in Heads |-> [d \in Drives |-> FALSE]] /\ covered = [h \in Heads |-> {}]
  /\ based = [h \in Heads |-> [d \in Drives |-> d \notin StartDead]] /\ took = [h \in Heads |-> {}]
  /\ bbase = [h \in Heads |-> [d \in Drives |-> d \notin StartDead]]
  /\ rset = [h \in Heads |-> {}] /\ expd = [h \in Heads |-> {}]
  /\ rw = [h \in Heads |-> [p \in Pools |-> InitRep(p)]]
  /\ pubs = [h \in Heads |-> [p \in Pools |-> IF InitOwner(p) = h THEN {InitRep(p)} ELSE {}]]
  /\ bwd = [h \in Heads |-> [d \in Drives |-> [p \in Pools |->
              IF InitOwner(p) = h /\ d \in Mem(p) \ StartDead THEN InitRep(p) ELSE NoRep]]]
  /\ rcv = [h \in Heads |-> [p \in Pools |-> IF InitOwner(p) = h THEN NoRep ELSE InitRep(p)]]
  /\ ackw = [h \in Heads |-> [d \in Drives |-> 0]]
  /\ pv = [p \in Pools |-> 1] /\ wsince = [h \in Heads |-> [p \in Pools |-> 0]]
  /\ cut = [h \in Heads |-> [p \in Pools |-> 0]] /\ ep = [h \in Heads |-> {}] /\ disp = [h \in Heads |-> {}] /\ bySil = [h \in Heads |-> {}]
  /\ rb = [h \in Heads |-> {}] /\ lost = [h \in Heads |-> {}] /\ ended = [h \in Heads |-> {}]
  /\ ev = (Scenario = "none") /\ tcount = 0 /\ stage2 = "none" /\ calm = 0 /\ bootBad = {}
  /\ kg = [d \in Drives |-> 0] /\ doom = [h \in Heads |-> FALSE] /\ fresh = [h \in Heads |-> FALSE] /\ kept = [h \in Heads |-> 0]
  /\ faults = 0
  /\ miss = [h \in Heads |-> {}]

(* ---- Time ---- *)
(* A tick whose passes did not cover the peer's drives restarts the count *)
(* rather than freezing it (review 5, V1); a stopped agent's stays.        *)
Reads(h, p) == Agent(h) /\ (CountFailedReads \/ p \in covered[h])
(* Heartbeats run every period: before time passes, each running agent   *)
(* has written its round where it counts and read every drive it reaches. *)
BeatsDone ==
  /\ (net /\ \A h \in Heads : Agent(h)) => \A h \in Heads, p \in Pools : seenAgo[h][p] = 0
  /\ \A h \in Heads : Agent(h) =>
       /\ Landed(h) # {} => beat[h]
       /\ scanned[h]
(* A head with any pool imported, or an import job queued, pets its       *)
(* watchdog only while alive (10.5): not alive for L + W, it has been     *)
(* restarted. Mutant PendBlind: a queued job does not count.              *)
Holding(h) == imported[h] # {} \/ (~PendBlind /\ pend[h] # {})
Tick ==
  /\ BeatsDone
  /\ NoLiveness \/ \A h \in Heads :
       /\ (up[h] /\ addr[h] # {}) => aliveAgo[h] + 1 <= L + (IF hung[h] \/ fresh[h] THEN W ELSE S)
       /\ (up[h] /\ Holding(h)) => aliveAgo[h] + 1 <= L + W
  /\ seenAgo' = [h \in Heads |-> [p \in Pools |->
                    IF Reads(h, p) THEN Min(seenAgo[h][p] + 1, SeenCap)
                    ELSE IF Agent(h) THEN 0 ELSE seenAgo[h][p]]]
  /\ aliveAgo' = [h \in Heads |-> Min(aliveAgo[h] + 1, AliveCap)]
  /\ beat' = [h \in Heads |-> FALSE] /\ scanned' = [h \in Heads |-> FALSE]
  /\ shown' = [h \in Heads |-> FALSE] /\ covered' = [h \in Heads |-> {}]
  /\ quiet' = [h \in Heads |-> IF ~Visible(h) THEN 2 ELSE IF quiet[h] > 0 THEN quiet[h] - 1 ELSE 0]
  /\ wsince' = [h \in Heads |-> [p \in Pools |->
                  IF p \in WPools(h) /\ Visible(h) /\ p \in ep[h]
                  THEN Min(wsince[h][p] + 1, 2) ELSE 0]]
  /\ ep' = [h \in Heads |-> {}]
  /\ rb' = [h \in Heads |-> {}]          \* a read-back serves only the period it was made in (8.4)
  /\ UNCHANGED <<up, hung, net, path, encl, regs, resv, kg, imported, pend, susp, addr,
                 rec, blk, tk, tkWait, met, unseen, guest, fcopy, faults, moved, based, took, miss, rset, bbase, expd, rw, pubs, bwd, rcv, ackw, pv, cut, bootBad>>

(* ---- Heartbeats ---- *)
(* Both networks: both agents running and the link up. Records merge. A  *)
(* head whose merged record gives a pool to the peer stops serving it    *)
(* (18.3, since 2026-12-21: it lets go, and the pool follows the record). *)
NetBeat ==
  /\ net /\ \A h \in Heads : Agent(h)
  (* Review 25's AA10 conversion (a served release made ordinary) is gone: *)
  (* under Wins a receiver serves only under its own claim (review 27,    *)
  (* AC3).                                                                 *)
  /\ LET m == MergeRec(rec["a"], rec["b"]) IN
     /\ rec' = IF NoNetMerge THEN rec ELSE [h \in Heads |-> m]
     (* 18.3 (the user's decision, 2026-12-21): a merge naming the peer   *)
     (* takes the address down; the head then exports (Export: the record *)
     (* names the peer) and the pool follows the record.                   *)
     /\ addr' = [h \in Heads |-> {p \in addr[h] : rec'[h][p].owner = h}]
  (* 10.1, 10.7: each takes the peer's list for a pool the peer writes   *)
  (* for and it does not; each acknowledges the other's, so the lists a   *)
  (* head must land on shrink to the one just sent.                       *)
  (* A pool moving to h, written for by neither, takes the list the giver *)
  (* reports as its export left it (12.1; review 5, L8). Each acknowledges *)
  (* the list it now holds: what a head must land on shrinks to exactly   *)
  (* that list, whichever head's it is (review 5, L2).                     *)
  /\ \A h \in Heads : Reported(h)
  /\ LET srcW(h, p) == p \in WPools(Peer(h)) /\ p \notin WPools(h)
         srcR(h, p) == p \notin WPools(h) \cup WPools(Peer(h)) /\ tk[h][p] = "moving"
                       /\ p \notin imported[h]
         inc(h, p) == rw[Peer(h)][p]
         (* Whichever head writes, a newer report the peer holds is        *)
         (* installed where there is no copy: a claim never promotes an    *)
         (* older list over the last writer's (review 6, M5).              *)
         take(h, p) == p \notin imported[h] /\ inc(h, p).v > rw[h][p].v
         (* The holder in contact retires the peer's lists for the pool    *)
         (* through every version made so far: a cutoff on its boot disk;  *)
         (* none at or below it is used for route (a) again (review 7, N1). *)
         retire(h, p) == BootOK(h) /\ p \in WPools(h) /\ p \notin WPools(Peer(h)) /\ tk[h][p] = "idle"   \* not during an attempt: deferred through the address (review 10, Q5)
         (* rcv: a newer report the peer made itself. The pool's holder,   *)
         (* in contact, drops what it received: the peer's old list stops  *)
         (* binding the peer once the holder no longer uses it (review 6,  *)
         (* M7).                                                            *)
         (* 18.6 (the user's decision, 2026-12-18): a head whose boot disk  *)
         (* cannot be written acknowledges nothing new and records no       *)
         (* cutoff: each needs a boot write first, and withholding them     *)
         (* only leaves the peer landing on more lists.                     *)
         nrcv == [h \in Heads |-> [p \in Pools |->
                    IF ~BootOK(h) THEN rcv[h][p]
                    ELSE IF (srcW(h, p) \/ srcR(h, p)) /\ inc(h, p).a = Peer(h)
                       /\ inc(h, p).v > rcv[h][p].v /\ inc(h, p).v > cut[h][p] THEN inc(h, p)
                    ELSE IF retire(h, p) THEN NoRep
                    ELSE rcv[h][p]]] IN
     /\ rw' = [h \in Heads |-> [p \in Pools |-> IF take(h, p) THEN inc(h, p) ELSE rw[h][p]]]
     /\ rcv' = nrcv
     /\ cut' = [h \in Heads |-> [p \in Pools |->
                 IF retire(h, p) THEN Max(cut[h][p], pv[p]) ELSE cut[h][p]]]
     (* Each acknowledges the version of the other's report it holds: a  *)
     (* head keeps the reports from that one on, or none if the peer     *)
     (* holds none of its (10.7; review 5, L2; review 6, M6).             *)
     (* Obligations end only on a retirement the writer records (its      *)
     (* cutoff) or on a later acknowledgement; a peer that merely holds   *)
     (* no received list ends nothing (review 8, O1).                      *)
     /\ pubs' = [h \in Heads |-> [p \in Pools |->
                  IF retire(Peer(h), p) THEN {}
                  ELSE IF nrcv[Peer(h)][p].v = 0 THEN pubs[h][p]
                  ELSE {e \in pubs[h][p] : e.v >= nrcv[Peer(h)][p].v}]]
  (* The peer's report of a drive's keys ends a guest mark on it: the     *)
  (* guest's key is read gone there (13.2; review 5, L12).                *)
  /\ guest' = [h \in Heads |-> {d \in guest[h] : h \in regs[d] \/ ~ReachD(Peer(h), d)}]
  /\ seenAgo' = [h \in Heads |-> [p \in Pools |-> 0]] /\ aliveAgo' = [h \in Heads |-> 0]
  /\ met' = [h \in Heads |-> TRUE] /\ shown' = [h \in Heads |-> TRUE]
  (* A two-way exchange earns the period for every pool each writes for.  *)
  /\ ep' = [h \in Heads |-> ep[h] \cup WPools(h)]
  /\ UNCHANGED <<up, hung, net, path, encl, regs, resv, kg, imported, pend, susp, blk, tk,
                 tkWait, fcopy, faults, unseen, beat, scanned, quiet, moved, covered, based, took, rb, miss, rset, bbase, expd, bwd, ackw, pv, wsince>>

(* h makes a new report when the drives its writes reach change (10.7,   *)
(* 11.2 step 2a): the next version, kept among those the peer may hold.  *)
Report(h, p) ==
  (* 18.6 (the user's decision, 2026-12-18): a head whose boot disk cannot *)
  (* be written still reports, unrecorded; at its next start it takes the  *)
  (* newest of its boot copy, its own blocks on the drives and what the    *)
  (* peer holds from it, which the model's kept rw stands for.             *)
  /\ Agent(h) /\ p \in WPools(h) /\ Stale(h, p)
  /\ LET e == [v |-> pv[p] + 1, w |-> NW(h, p), a |-> h] IN
     /\ rw' = [rw EXCEPT ![h][p] = e]
     /\ pubs' = [pubs EXCEPT ![h][p] = @ \cup {e}]
  /\ pv' = [pv EXCEPT ![p] = @ + 1]
  /\ UNCHANGED <<up, hung, net, path, encl, regs, resv, kg, imported, pend, susp, addr, rec, blk,
                 tk, tkWait, met, seenAgo, aliveAgo, unseen, guest, fcopy, faults, beat, scanned, quiet, shown, moved, covered, based, took, rb, miss, rset, bbase, expd, bwd, rcv, ackw, wsince, cut, ep>>

(* h writes its slot on the set drives of the pools it writes for (10.7); *)
(* it lands where h can write, and counts for h's liveness only if alive *)
(* on each of those pools. The slot carries h's record as of now.        *)
DiskBeat(h) ==
  (* OneBeat (scenario runs): one beat a round, and one more if the first *)
  (* was not credited and this one would be: a head beats every second, so *)
  (* a round in which it took a set drive after its beat ends credited     *)
  (* (found by the settle runs, 2026-12-19: a take ended at the round's    *)
  (* end because its one beat came between its two preempts).              *)
  /\ Agent(h) /\ Landed(h) # {} /\ Reported(h)
  /\ ~OneBeat \/ ~beat[h] \/ (~shown[h] /\ Credit(h))
  /\ aliveAgo' = IF Credit(h) THEN [aliveAgo EXCEPT ![h] = 0] ELSE aliveAgo
  /\ unseen' = [unseen EXCEPT ![Peer(h)] = [d \in Drives |-> @[d] \/ d \in Landed(h)]]
  /\ beat' = [beat EXCEPT ![h] = TRUE]
  /\ shown' = IF Credit(h) THEN [shown EXCEPT ![h] = TRUE] ELSE shown
  (* The pools this period's rounds wrote for (review 7, N2): a pool earns *)
  (* the period only at a round that credited h while it wrote for it,   *)
  (* and loses it at any later round of the period that did not.         *)
  (* A round that did not credit h voids the period for every pool it   *)
  (* wrote for (review 8, O8).                                            *)
  /\ ep' = [ep EXCEPT ![h] = IF Credit(h) THEN (@ \cap WPools(h)) \cup WPools(h)
                             ELSE @ \ WPools(h)]
  (* A block carries h's entries for the pools it owns: its claims.       *)
  /\ blk' = [blk EXCEPT ![h] = [p \in Pools |->
                  IF rec[h][p].owner = h THEN rec[h][p] ELSE InitRec[p]]]
  (* The round carries, on each drive it lands on, h's report for every   *)
  (* pool it writes for (10.7).                                            *)
  /\ bwd' = [bwd EXCEPT ![h] = [d \in Drives |->
               IF d \in Landed(h)
               THEN [p \in Pools |-> IF p \in WPools(h) THEN rw[h][p] ELSE NoRep]
               ELSE @[d]]]
  (* The floor (10.8): a round whose reports landed, read back, on half   *)
  (* the drives (rounded up) publishes them; the peer can take only after *)
  (* a strict-majority sweep (MajFresh), which meets them, so the lists   *)
  (* older than the published one no longer bind this head.              *)
  /\ pubs' = IF Broadcast /\ 2 * Cardinality(Landed(h)) >= Cardinality(Drives)
             THEN [pubs EXCEPT ![h] = [p \in Pools |->
                    IF p \in WPools(h) THEN {e \in @[p] : e.v >= rw[h][p].v} ELSE @[p]]]
             ELSE pubs
  /\ UNCHANGED <<up, hung, net, path, encl, regs, resv, kg, imported, pend, susp, addr,
                 rec, tk, tkWait, met, seenAgo, guest, fcopy, faults, scanned, quiet, moved, covered, based, took, rb, miss, rset, bbase, expd, rcv, ackw, pv, wsince, rw, cut>>

(* r reads the peer's slot on every drive it reaches. A changed slot is   *)
(* a sign of life now, and brings the peer's entries for pools it owns;  *)
(* a pass that reads no changed slot brings no record (review 3, T2).    *)
Scan(r) ==
  /\ Agent(r) /\ (~scanned[r] \/ (~OneScan /\ ~ScanDone(r)))
  /\ scanned' = [scanned EXCEPT ![r] = TRUE]
  (* A scan reads every reachable drive's holder, as a read-back does: a  *)
  (* drive found not r's leaves its read-backs, and a member r preempted  *)
  (* in its take found held by another or by none spends a take without  *)
  (* waits (11.6, 12.1; review 33, AI5: an enclosure reset seen first by  *)
  (* a scan left the old read-backs standing).                             *)
  /\ LET gone == {d \in Drives : ReachD(r, d) /\ resv[d] # r}
         sp == {d \in gone : Spent(r, d) /\ tk[r][PoolOf(d)] \in {"claimed", "imported"}} IN
     /\ rb' = [rb EXCEPT ![r] = @ \ gone]
     /\ tkWait' = [tkWait EXCEPT ![r] = [p \in Pools |-> @[p] \/ \E d \in sp : PoolOf(d) = p]]
  (* Review 14, U12: a claimed take by silence is covered only if this    *)
  (* scan also reached its required set, so a reason to give up comes    *)
  (* from what a scan observed, never from the raw path state.           *)
  /\ covered' = [covered EXCEPT ![r] = {p \in Pools : Covers(r, p)
                     /\ (tk[r][p] # "claimed" \/ Req(r, p) \subseteq Reached(r, p))}]
  /\ based' = [based EXCEPT ![r] = [d \in Drives |-> @[d] \/ ReachD(r, d)]]
  /\ bbase' = [bbase EXCEPT ![r] = [d \in Drives |-> @[d] \/ BlkR(r, d)]]
  /\ rset' = [rset EXCEPT ![r] = {d \in SetDrives : ReachD(r, d)}]
  /\ LET q == Peer(r) IN
     /\ seenAgo' = IF Sign(r) THEN [seenAgo EXCEPT ![r] = [p \in Pools |-> 0]] ELSE seenAgo
     (* A changed block, or one read for the first time (a baseline:      *)
     (* not a sign, but its report is evidence), brings the peer's list,  *)
     (* if it is no older than the one r last acknowledged (it is among  *)
     (* those the peer may still hold), and r has no copy (10.7; review   *)
     (* 5, L2, L5, L6).                                                   *)
     (* Each drive's block as last written there; the newest version read *)
     (* wins, never an older one (review 6, M5).                          *)
     /\ LET rd == {d \in Drives : BlkR(r, d) /\ (unseen[r][d] \/ ~bbase[r][d])}
            cand(p) == {bwd[q][d][p] : d \in rd} \cup {NoRep}
            best(p) == CHOOSE e \in cand(p) : \A f \in cand(p) : f.v <= e.v
            ack(p) == LET A == {ackw[q][d] : d \in {e \in Mem(p) : ReachD(r, e)}} \cup {0}
                      IN CHOOSE m \in A : \A n \in A : n <= m
        IN /\ rw' = [rw EXCEPT ![r] = [p \in Pools |->
                       IF best(p).v > rw[r][p].v /\ p \notin imported[r] THEN best(p) ELSE rw[r][p]]]
           /\ rcv' = [rcv EXCEPT ![r] = [p \in Pools |->
                       IF BootOK(r) /\ best(p).v > rcv[r][p].v /\ best(p).a = q /\ p \notin imported[r]
                          /\ best(p).v > cut[r][p]
                       THEN best(p) ELSE rcv[r][p]]]
           (* The peer's acknowledgement slots on the drives r reaches: r   *)
           (* keeps its reports from the newest acknowledged on (10.7).   *)
           /\ pubs' = [pubs EXCEPT ![r] = [p \in Pools |-> {e \in pubs[r][p] : e.v >= ack(p)}]]
           (* A block brings the peer's own entries (its claims), a move's *)
           (* claim included (18.3; review 33, AI6).                         *)
           /\ rec' = IF ~BlockRead(r) THEN rec ELSE [rec EXCEPT ![r] =
                [p \in Pools |-> IF /\ blk[q][p].owner = q
                                    /\ Wins(blk[q][p], rec[r][p])
                                 THEN blk[q][p] ELSE rec[r][p]]]
     /\ unseen' = [unseen EXCEPT ![r] = [d \in Drives |-> @[d] /\ ~BlkR(r, d)]]
     /\ moved' = [moved EXCEPT ![r] = [d \in Drives |-> @[d] /\ ~ReachD(r, d)]]

  /\ UNCHANGED <<up, hung, net, path, encl, regs, resv, kg, imported, pend, susp, addr,
                 blk, tk, met, aliveAgo, guest, fcopy, faults, beat, quiet, shown, took, miss, expd, bwd, ackw, pv, wsince, cut, ep>>

(* ---- A serving head's duties ---- *)
(* 10.5: not alive for L, drop every address. Letting go is never gated.  *)
(* The guard drops the addresses whether or not the agent still runs     *)
(* (C2, C4: a stopped head drops them too).                               *)
StopNotAlive(h) ==
  /\ up[h] /\ ~hung[h] /\ ((~NoLiveness /\ ~Alive(h) /\ ~fresh[h]) \/ doom[h] \/ Doomed(h)) /\ addr[h] # {}
  /\ addr' = [addr EXCEPT ![h] = {}]
  /\ UNCHANGED <<up, hung, net, path, encl, regs, resv, kg, imported, pend, susp, rec, blk,
                 tk, tkWait, met, seenAgo, aliveAgo, unseen, guest, fcopy, faults, beat, scanned, quiet, shown, moved, covered, based, took, rb, miss, rset, bbase, expd, rw, pubs, bwd, rcv, ackw, pv, wsince, cut, ep>>

(* 9.2 (2026-12-21, the user's decision): the peer's key on a member h     *)
(* imported its pool without is old when its generation is below h's      *)
(* entry: h preempts it, and it does not stop h. At h's generation or      *)
(* above it is the peer's take: h stops (9.3).                             *)
OldKey(h, d) == d \in miss[h] /\ resv[d] = Peer(h) /\ kg[d] < rec[h][PoolOf(d)].n
PeerKey(h, d) == ReachD(h, d) /\ resv[d] = Peer(h) /\ ~OldKey(h, d)
(* 9.3: its key gone from a member it reads, it stops serving the pool.   *)
KeyGone(h, p) ==
  /\ ~KeepServing /\ Agent(h) /\ p \in addr[h]
  /\ \/ p \in disp[h]
     \/ \E d \in Mem(p) : ReachD(h, d) /\ resv[d] \notin {h, None}
                          /\ ~OldKey(h, d)
     (* 8.6 step 1: a reset member whose blocks show the peer's newer claim *)
     (* stops the pool (review 25, AA4).                                   *)
     \/ \E d \in Mem(p) : BlkR(h, d) /\ resv[d] = None
                          /\ Newer(blk[Peer(h)][p], rec[h][p])
     (* 18.3: its record, merged from the blocks too, names the peer (review *)
     (* 26, AB4: a scan that installed the claim first left nothing to     *)
     (* compare); a planned move's giver lets go this way too (S1).        *)
     \/ rec[h][p].owner # h
  (* A member with no reservation and no newer claim (a bare reset) keeps  *)
  (* the address: 8.6 decides it (9.1, the user's decision, 2026-12-21).  *)
  (* Reassertion (ReReg, ReTake) is modelled by 8.6's fresh-answer branch  *)
  (* only (OwnOK), the more restrictive of its two (review 25, AA4).      *)
  /\ addr' = [addr EXCEPT ![h] = @ \ {p}]
  /\ UNCHANGED <<up, hung, net, path, encl, regs, resv, kg, imported, pend, susp, rec, blk,
                 tk, tkWait, met, seenAgo, aliveAgo, unseen, guest, fcopy, faults, beat, scanned, quiet, shown, moved, covered, based, took, rb, miss, rset, bbase, expd, rw, pubs, bwd, rcv, ackw, pv, wsince, cut, ep>>

(* A pool it does not serve is exported, unless suspended. A copy that    *)
(* TrueNAS imported by itself goes with it.                               *)
(* In the settle runs only with a reason the protocol gives: the record   *)
(* no longer names it the owner (a move's claim included), or the        *)
(* copy is TrueNAS's own, or it once read the peer's key holding a       *)
(* member (9.3: a duty kept in disp until the export; not a member it     *)
(* imported without, 9.2). Out of the model's scope: a double import of  *)
(* two writable copies (decision 27; excluded by NoDualWriter) and the    *)
(* set larger than five drives of 10.7 (review 18, D7). A pool it owns    *)
(* it resumes (10.5; runbook 9.11), never exports on                     *)
(* a whim                                                                  *)
(* (found by the settle run MC_set3_path, 2026-12-21: with both networks  *)
(* down, A's path came back and A exported instead of resuming, and the   *)
(* takeover by silence that followed missed the settle bound). Safety     *)
(* runs keep every export.                                                 *)
(* 8.8 (2026-12-11): it removes its key from each member it does not hold *)
(* (one the pool was imported without, still the peer's); a member it    *)
(* cannot reach stays marked, its key removed once reached (DropKey).     *)
(* Found by MC_shared_claims: exporting forgot the key, and it stayed.   *)
Stray(h, p) == {d \in Mem(p) : h \in regs[d] /\ resv[d] # h /\ d \notin guest[h]}
(* A gain of p waits while h's guest key may still be on a drive of p      *)
(* (13.2): through it, a copy of p on h would write beside the peer. Since *)
(* review 7 the server heartbeat writes through a guest key every few      *)
(* seconds, so the mark is scoped to the pool of the drive, as review 5's  *)
(* L12 asked; before, every gain waited.                                    *)
GuestFree(h, p) == guest[h] \cap Mem(p) = {}
Export(h, p) ==
  /\ Agent(h) /\ p \in imported[h] /\ p \notin addr[h] /\ p \notin susp[h]
  /\ tk[h][p] = "idle"
  /\ \/ ~Eager \/ rec[h][p].owner # h
     \/ p \in fcopy[h] \/ p \in disp[h]
  /\ \E d \in Mem(p) : CanWrite(h, d)
  /\ ~Stale(h, p)                     \* the final list first (review 8, O11)
  /\ wsince' = [wsince EXCEPT ![h][p] = 0] /\ ep' = [ep EXCEPT ![h] = @ \ {p}]
  /\ imported' = [imported EXCEPT ![h] = @ \ {p}]
  /\ fcopy' = [fcopy EXCEPT ![h] = @ \ {p}]
  /\ regs' = IF KeepStrayKeys THEN regs
             ELSE [d \in Drives |-> IF d \in Stray(h, p) /\ ReachD(h, d)
                                    THEN regs[d] \ {h} ELSE regs[d]]
  /\ miss' = [miss EXCEPT ![h] = (@ \ Mem(p))
                 \cup (IF KeepStrayKeys THEN {} ELSE {d \in Stray(h, p) : ~ReachD(h, d)})]
  /\ UNCHANGED <<up, hung, net, path, encl, resv, kg, pend, susp, addr, rec, blk, tk,
                 tkWait, met, seenAgo, aliveAgo, unseen, guest, faults, beat, scanned, quiet, shown, moved, covered, based, took, rb, rset, bbase, expd, rw, pubs, bwd, rcv, ackw, pv, cut>>
(* 8.8: a key left on a member of a pool this head no longer has, out of  *)
(* reach when it exported, is removed once the member is reached.         *)
DropKey(h, d) ==
  /\ ~KeepStrayKeys /\ Agent(h) /\ ReachD(h, d) /\ d \in miss[h]
  /\ PoolOf(d) \notin imported[h] \cup pend[h]
  /\ regs' = [regs EXCEPT ![d] = IF resv[d] # h THEN @ \ {h} ELSE @]
  /\ miss' = [miss EXCEPT ![h] = @ \ {d}]
  /\ UNCHANGED <<up, hung, net, path, encl, resv, kg, imported, pend, susp, addr, rec, blk, tk,
                 tkWait, met, seenAgo, aliveAgo, unseen, guest, fcopy, faults, beat, scanned, quiet, shown, moved, covered, based, took, rb, rset, bbase, expd, rw, pubs, bwd, rcv, ackw, pv, wsince, cut, ep>>

(* Why an attempt is given up, before or after its open (11.6).         *)
AbandonWhy(h, p) ==
  \/ rec[h][p].owner # h
  (* A move's claim waiting for the giver ends when contact is lost: the  *)
  (* claim stays in the record, and the ordinary start of its own pool     *)
  (* (ServeOwn) or a takeover finishes it (S1).                            *)
  \/ tk[h][p] = "moving" /\ ~(net /\ Agent(Peer(h)))
  \/ tk[h][p] \in {"own", "ownImported"} /\ ~OwnOK(h, p)
  \/ /\ tk[h][p] \in {"claimed", "imported"} /\ p \in bySil[h] /\ seenAgo[h][p] < H   \* a take by silence only (review 30, AF10)
     /\ took[h] \cap Mem(p) = {}
  \/ tk[h][p] \in {"claimed", "imported"} /\ p \in ended[h]
  (* Before the open, a pass of this period that no longer covers the     *)
  (* pool (a changed report installed, a drive of the route unread), or a *)
  (* member of the required set out of reach, ends a take by silence      *)
  (* (11.2 step 2a; review 11, R6). After the preempt a mere sign of life  *)
  (* only restarts the wait (the clause above needs took empty).          *)
  \/ /\ tk[h][p] = "claimed" /\ tkWait[h][p]
     /\ scanned[h] /\ p \notin covered[h]
  (* The same for a start of its own pool: before the open, a drive of the *)
  (* newest list it holds out of reach ends it (11.2 step 2a: the check   *)
  (* comes before every take; found by the settle runs, 2026-12-17).      *)
  \/ /\ tk[h][p] \in {"own", "moving"} /\ p \notin imported[h] \cup pend[h]
     /\ ~(Req(h, p) \subseteq Reached(h, p))
  (* The same for a planned move's waiting claim, whose gate              *)
  (* is the same check (found by the settle runs, 2026-12-18: the taker's *)
  (* path lost after its claim left it claimed for ever, and the old       *)
  (* owner, reaching every drive, could not take the pool back).           *)
  (* Any take, by silence too (found by the settle runs, 2026-12-19: a    *)
  (* take by silence that lost a drive after its first preempt read no     *)
  (* pass, so its cover clause never fired, and it stayed claimed for ever *)
  (* beside a peer up, in contact and reaching every drive).              *)
  \/ /\ tk[h][p] = "claimed" /\ p \notin imported[h] \cup pend[h]
     /\ ~(Req(h, p) \subseteq Reached(h, p))
  (* 12.1 (review 28, AD16; review 29, AE7): a move's take spent before   *)
  (* its import is queued (a member lost, a stall) is abandoned. Only a  *)
  (* take that began without waits (not bySil); after queueing it goes   *)
  (* on with every wait.                                                   *)
  \/ /\ tk[h][p] = "claimed" /\ p \notin imported[h] \cup pend[h]
     /\ tkWait[h][p] /\ p \notin bySil[h]
  (* 10.7 (review 30, AF11): an attempt that displaced the peer and holds *)
  (* no set drive of the pool any more cannot land for it: it retires     *)
  (* before queueing, so no credit from another pool carries it on.       *)
  \/ /\ tk[h][p] \in {"claimed", "own"} /\ p \notin imported[h] \cup pend[h]
     /\ took[h] \cap Mem(p) # {} /\ SetOf(p) # {} /\ p \notin HeldPools(h)
  (* 18.6: an attempt whose head's boot disk can no longer be written ends *)
  (* before its import is queued: each further step needs a boot write.    *)
  \/ /\ tk[h][p] \in {"moving", "claimed", "own"} /\ p \notin imported[h] \cup pend[h]
     /\ ~BootOK(h)
  (* 11.2 steps 3 and 4 (review 25, AA5): a claimed take that reads a peer *)
  (* key at its own generation or above on a member ends before its open:  *)
  (* the peer took the pool after it (its record lags).                    *)
  \/ /\ tk[h][p] = "claimed" /\ p \notin imported[h] \cup pend[h]
     /\ \E d \in Mem(p) : ReachD(h, d) /\ resv[d] = Peer(h) /\ kg[d] >= rec[h][p].n
  (* An unqueued attempt whose preflight fails ends: no more than half the *)
  (* shelf reached (10.8), so it cannot go on (review 25, AA7).            *)
  \/ /\ tk[h][p] \in {"moving", "claimed", "own"} /\ p \notin imported[h] \cup pend[h]
     /\ ~MajReach(h)
(* The duty to dispose (review 10, Q6): the reason, once seen with a job  *)
(* or copy under way, is kept (disp) until the attempt is given up or the *)
(* host restarts, so a reason that later goes away (contact returning)    *)
(* does not let the same attempt gain the pool.                            *)
Disp(h, p) == p \in disp[h] \/ (tk[h][p] # "idle" /\ AbandonWhy(h, p))
SilNext ==
  bySil' = [h \in Heads |->
             {p \in Pools : up'[h] /\ (tk'[h][p] # "idle" \/ p \in addr'[h])
                            /\ IF tk[h][p] = "idle" /\ tk'[h][p] = "claimed"
                               THEN tkWait'[h][p] ELSE p \in bySil[h]}]
(* 9.3: a copy whose head read the peer's key holding a member (not one  *)
(* it imported without, 9.2) is to be exported, never resumed, until it   *)
(* is gone (review 18, D7: the duty outlives the path it was read on).     *)
(* Latched by a step that reads the holders (a scan, or KeyGone acting on *)
(* the key) with the key there, an open copy awaiting its address        *)
(* included; never by a fault or another head's step (review 19, E8;     *)
(* review 20, F6; review 21, G6). The duty itself drops the address *)
(* (KeyGone) and bars a reclaim. Only the peer's old key (OldKey) on a    *)
(* member h imported without is exempt (2026-12-21: keys carry the        *)
(* generation). A read-back of one member that shows the peer's key        *)
(* latches it too (review 22, H11).                                        *)
KeySeen(h, p) == Agent(h) /\ \E d \in Mem(p) : PeerKey(h, d)

(* No step raises an address again on a copy that keeps running: a member *)
(* found reset (no reservation) no longer takes the address down (KeyGone; *)
(* 9.1 and 8.6, the user's decision, 2026-12-21), and a head that stops   *)
(* being alive reboots (10.5). The address rises only after an import.    *)

(* ---- Guest writes (13.2) ---- *)
(* With the networks down, a head writes its slot on one drive its peer  *)
(* holds: it registers a guest key there and writes (an acknowledgement, *)
(* 10.7, or a rotation visit, 10.8). Only with no copy and no job of that *)
(* pool, and no takeover of it under way; allowed at any moment the       *)
(* networks are down and the peer serves the pool.                        *)
Answer(r, d) ==
  /\ Agent(r) /\ BootOK(r) /\ ~net /\ ReachD(r, d) /\ guest[r] = {}
  (* BootOK: the guest key is recorded on the boot disk first (8.8, 18.6). *)
  /\ resv[d] = Peer(r) /\ r \notin regs[d]
  (* The peer serves the pool.                                             *)
  /\ PoolOf(d) \in addr[Peer(r)]
  /\ tk[r][PoolOf(d)] = "idle"
  /\ GuestAny \/ (PoolOf(d) \notin imported[r] /\ PoolOf(d) \notin pend[r])
  /\ regs' = [regs EXCEPT ![d] = @ \cup {r}]
  /\ guest' = [guest EXCEPT ![r] = {d}]
  (* The slot carries r's acknowledgement of the list it holds (10.7).    *)
  /\ ackw' = [ackw EXCEPT ![r][d] = rcv[r][PoolOf(d)].v]
  /\ UNCHANGED <<up, hung, net, path, encl, resv, kg, imported, pend, susp, addr, rec, blk,
                 tk, tkWait, met, seenAgo, aliveAgo, unseen, fcopy, faults, beat, scanned, quiet, shown, moved, covered, based, took, rb, miss, rset, bbase, expd, rw, pubs, bwd, rcv, pv, wsince, cut, ep>>
(* The guest removes its key once it has written.                         *)
GuestOut(r) ==
  /\ Agent(r) /\ guest[r] # {}
  /\ \A d \in guest[r] : ReachD(r, d)
  /\ regs' = [d \in Drives |-> IF d \in guest[r] /\ resv[d] # r THEN regs[d] \ {r}
                                ELSE regs[d]]
  /\ guest' = [guest EXCEPT ![r] = {}]
  /\ UNCHANGED <<up, hung, net, path, encl, resv, kg, imported, pend, susp, addr, rec, blk,
                 tk, tkWait, met, seenAgo, aliveAgo, unseen, fcopy, faults, beat, scanned, quiet, shown, moved, covered, based, took, rb, miss, rset, bbase, expd, rw, pubs, bwd, rcv, ackw, pv, wsince, cut, ep>>
(* The holder removes the peer's key registered beside its own: at the    *)
(* window's end (the guest key), or any stray key (9.2, 8.8).             *)
Evict(h, d) ==
  /\ ~KeepStrayKeys /\ Agent(h) /\ ReachD(h, d)
  /\ resv[d] = h /\ Peer(h) \in regs[d]
  /\ PoolOf(d) \in addr[h] \/ d \in guest[Peer(h)]
  /\ regs' = [regs EXCEPT ![d] = {h}]
  (* The guest's mark stays until the guest itself reads its key gone     *)
  (* (GuestOut, Restart): it is the guest's own record (review of         *)
  (* 2026-12-11, K11).                                                    *)
  /\ UNCHANGED <<susp, up, hung, net, path, encl, resv, kg, imported, pend, addr, rec, blk,
                 tk, tkWait, met, seenAgo, aliveAgo, unseen, guest, fcopy, faults, beat, scanned, quiet, shown, moved, covered, based, took, rb, miss, rset, bbase, expd, rw, pubs, bwd, rcv, ackw, pv, wsince, cut, ep>>

(* ---- Takeover (11) ---- *)
(* By silence: claim with the next generation, the address to wait. Only  *)
(* on a fresh pass, and with no guest key of its own.                     *)
(* The fresh majority sweep (10.8; fifteenth review V1, sixteenth B1):   *)
(* with broadcast, a take reads every drive it reaches in this tick, with *)
(* nothing changed since, and they are a strict majority of the drives;  *)
(* at its claim and again before its first acquisition. A head writes    *)
(* only on drives it holds here, so a broadcast lands only there: fewer  *)
(* floors than the protocol allows, never more.                           *)
MajFresh(h) == ~Broadcast \/ NoFreshMajority
               \/ (scanned[h] /\ ScanDone(h) /\ MajReach(h))
ClaimSilentG(h, p) ==
  /\ Agent(h) /\ ReachAny(h) /\ seenAgo[h][p] >= H /\ Fresh(h, p) /\ GuestFree(h, p) /\ BootOK(h)   \* the claim is a boot write (18.6; in the guard, review 25, AA19)
  /\ MajFresh(h)
  /\ tk[h][p] = "idle" /\ p \notin imported[h] /\ p \notin pend[h]
  \* A pool whose members are all h's already is claimed the same way: h
  \* holds no copy, job or take of it (above), so what is missing is the
  \* claim, the read-back and the import (11.1, 15.2; 2026-12-11: excluding
  \* it left a head that came back alone unable to serve its own pool,
  \* MC_progress_clear; ha-scenarios note 14).
  /\ rec[h][p].n < MaxGen
ClaimSilent(h, p) ==
  /\ ClaimSilentG(h, p)
  /\ rec' = [rec EXCEPT ![h][p] = [n |-> rec[h][p].n + 1, by |-> h,
                                   owner |-> h]]
  (* The lists the peer may hold are kept: a claim does not retire them   *)
  (* (review 5, L1).                                                       *)
  /\ expd' = [expd EXCEPT ![h] = @ \ {p}]
  /\ tk' = [tk EXCEPT ![h][p] = "claimed"]
  /\ tkWait' = [tkWait EXCEPT ![h][p] = TRUE]
  /\ wsince' = [wsince EXCEPT ![h][p] = 0] /\ ep' = [ep EXCEPT ![h] = @ \ {p}]   \* a new attempt earns afresh (review 8, O8)
  /\ UNCHANGED <<up, hung, net, path, encl, regs, resv, kg, imported, pend, susp, addr, blk,
                 met, seenAgo, aliveAgo, unseen, guest, fcopy, faults, beat, scanned, quiet, shown, moved, covered, based, took, miss, rset, bbase, rw, pubs, bwd, rcv, ackw, pv, cut>>
  /\ rb' = [rb EXCEPT ![h] = @ \ Mem(p)]   \* and the step it was made for
(* C1 (the user's decision, 2026-12-21): a pool the peer owns in both    *)
(* records but holds none of (no copy, job, take or address) and cannot   *)
(* take (it reaches no member, not every drive of its newest list, or not *)
(* more than half the shelf) is taken by h on the peer's fresh word over  *)
(* a network, with a claim at the next generation and no waits (9.5).     *)
(* It replaced the hand-back (12.2) and the hand-off (12.4 item 7).      *)
WordOK(h, p) ==
  /\ net /\ Agent(Peer(h)) /\ BootOK(Peer(h))   \* its word journaled (15.2; review 26, AB1)
  /\ p \notin imported[Peer(h)] \cup pend[Peer(h)] \cup addr[Peer(h)]
  /\ tk[Peer(h)][p] = "idle"
  /\ rec[Peer(h)][p] = rec[h][p] /\ rec[h][p].owner = Peer(h)
  /\ \/ Reached(Peer(h), p) = {} \/ ~(Req(Peer(h), p) \subseteq Reached(Peer(h), p))
     \/ ~MajReach(Peer(h))
WordTake(h, p) ==
  /\ Agent(h) /\ BootOK(h) /\ ReachAny(h) /\ met[h] /\ GuestFree(h, p)
  /\ WordOK(h, p) /\ MajFresh(h) /\ MajReach(h)
  /\ rw[h][p].w # {} /\ Req(h, p) \subseteq Reached(h, p)
  /\ tk[h][p] = "idle" /\ p \notin imported[h] /\ p \notin pend[h]
  /\ rec[h][p].n < MaxGen
  /\ rec' = [rec EXCEPT ![h][p] = [n |-> rec[h][p].n + 1, by |-> h,
                                   owner |-> h]]
  /\ expd' = [expd EXCEPT ![h] = @ \ {p}]
  (* Review 25, AA1, and review 26, AB5: it only records the claim. The    *)
  (* ordinary start of its own pool does the rest (ServeOwn, 15.2): the     *)
  (* records merged first, the peer's fresh answer on the new entry before  *)
  (* every gain (OwnOK). The first answer never carries past the claim.    *)
  /\ UNCHANGED <<up, hung, net, path, encl, regs, resv, kg, imported, pend, susp, addr, blk,
                 tk, tkWait, wsince, ep, rb,
                 met, seenAgo, aliveAgo, unseen, guest, fcopy, faults, beat, scanned, quiet, shown, moved, covered, based, took, miss, rset, bbase, rw, pubs, bwd, rcv, ackw, pv, cut>>
(* Its own pool, in contact with its peer, whose fresh report says it    *)
(* does not hold the pool (15.2; decision 27). Mutant StaleOwn: on a     *)
(* merge from the past, without the peer's fresh report.                 *)
ServeOwn(h, p) ==
  /\ Agent(h) /\ BootOK(h) /\ ReachAny(h) /\ met[h] /\ GuestFree(h, p)
  /\ OwnOK(h, p)
  /\ rec[h][p].owner = h
  /\ tk[h][p] = "idle" /\ p \notin imported[h] /\ p \notin pend[h]
  (* The take's preflight first, so a start it would at once abandon is   *)
  (* not begun (review 25, AA7): every drive of its newest list, and more *)
  (* than half the shelf.                                                  *)
  /\ rw[h][p].w # {} /\ Req(h, p) \subseteq Reached(h, p) /\ MajReach(h)
  /\ tk' = [tk EXCEPT ![h][p] = IF OwnPreempts THEN "claimed" ELSE "own"]
  /\ tkWait' = [tkWait EXCEPT ![h][p] = FALSE]
  /\ wsince' = [wsince EXCEPT ![h][p] = 0] /\ ep' = [ep EXCEPT ![h] = @ \ {p}]   \* a new attempt earns afresh (review 8, O8)
  /\ UNCHANGED <<up, hung, net, path, encl, regs, resv, kg, imported, pend, susp, addr,
                 rec, blk, met, seenAgo, aliveAgo, unseen, guest, fcopy, faults, beat, scanned, quiet, shown, moved, covered, based, took, miss, rset, bbase, expd, rw, pubs, bwd, rcv, ackw, pv, cut>>
  /\ rb' = [rb EXCEPT ![h] = @ \ Mem(p)]   \* and the step it was made for

(* ---- A planned move (12.1; S1, the user's decision of 2026-12-22) ---- *)
(* The receiver claims first, on the giver's request and its own          *)
(* preflight, over a network. The giver obeys the merge (18.3: its record *)
(* names the peer, so KeyGone drops the address and Export exports). On   *)
(* the giver's answer that it holds none of the pool (OwnOK stands for   *)
(* its journaled answer to the request, 15.2), carrying its final list,  *)
(* the receiver takes it with no waits and no further answers            *)
(* (TakeMoved). No release,                                               *)
(* no giver's bar: the giver's merged record naming the receiver is its   *)
(* only binding.                                                            *)
MoveClaim(h, p) ==
  /\ net /\ Agent(h) /\ Agent(Peer(h)) /\ BootOK(h) /\ BootOK(Peer(h))
  /\ rec[h][p] = rec[Peer(h)][p] /\ rec[h][p].owner = Peer(h) /\ rec[h][p].n < MaxGen
  /\ p \in addr[Peer(h)] /\ p \notin susp[Peer(h)] /\ tk[Peer(h)][p] = "idle"
  /\ tk[h][p] = "idle" /\ p \notin imported[h] \cup pend[h] /\ GuestFree(h, p)
  (* The receiver's preflight (11.2 step 2c): every drive of the newest   *)
  (* list it holds, and more than half the shelf.                          *)
  /\ rw[h][p].w # {} /\ Req(h, p) \subseteq Reached(h, p) /\ MajReach(h)
  /\ rec' = [rec EXCEPT ![h][p] = [n |-> rec[h][p].n + 1, by |-> h,
                                   owner |-> h]]
  /\ expd' = [expd EXCEPT ![h] = @ \ {p}]
  /\ tk' = [tk EXCEPT ![h][p] = "moving"]
  /\ UNCHANGED <<up, hung, net, path, encl, regs, resv, kg, imported, pend, susp, addr, blk,
                 tkWait, wsince, ep, rb,
                 met, seenAgo, aliveAgo, unseen, guest, fcopy, faults, beat, scanned, quiet, shown, moved, covered, based, took, miss, rset, bbase, rw, pubs, bwd, rcv, ackw, pv, cut>>
(* The claim rests on a fresh read of more than half the shelf (10.8;    *)
(* review 33, AI4). The scenario's claim (Event) is made from the initial *)
(* state, which stands for a steady cluster whose views are current.     *)
Move(h, p) == ~Eager /\ MajFresh(h) /\ MoveClaim(h, p)
(* The giver has let go (merged, no copy, no job, no address, no attempt),*)
(* as its fresh report says: from here the take needs no answer (S1 (c)). *)
TakeMoved(h, p) ==
  /\ Agent(h) /\ BootOK(h) /\ ReachAny(h) /\ GuestFree(h, p)
  /\ tk[h][p] = "moving" /\ rec[h][p].owner = h /\ rec[h][p].by = h
  /\ OwnOK(h, p) /\ tk[Peer(h)][p] = "idle"
  (* The answer carries the giver's list as its export left it: the take  *)
  (* is judged on that list, never on one held from before (12.1 step 3;  *)
  (* review 33, AI4).                                                       *)
  /\ rw[Peer(h)][p].v <= rw[h][p].v
  /\ MajFresh(h)
  /\ rw[h][p].w # {} /\ Req(h, p) \subseteq Reached(h, p) /\ MajReach(h)
  /\ tk' = [tk EXCEPT ![h][p] = "claimed"]
  /\ tkWait' = [tkWait EXCEPT ![h][p] = FALSE]
  /\ wsince' = [wsince EXCEPT ![h][p] = 0] /\ ep' = [ep EXCEPT ![h] = @ \ {p}]
  /\ UNCHANGED <<up, hung, net, path, encl, regs, resv, kg, imported, pend, susp, addr,
                 rec, blk, met, seenAgo, aliveAgo, unseen, guest, fcopy, faults, beat, scanned, quiet, shown, moved, covered, based, took, miss, rset, bbase, expd, rw, pubs, bwd, rcv, ackw, pv, cut>>
  /\ rb' = [rb EXCEPT ![h] = @ \ Mem(p)]

(* A takeover by silence of a pool with a member outside Persist touches *)
(* the drives only after the old head's deadline, on a fresh pass (11.2, *)
(* 11.3): by then the old head has been restarted by its watchdog, so no *)
(* stale copy remains to write when those drives forget their            *)
(* reservations. Where every member keeps them, the preempt fences the   *)
(* old copy for good.                                                     *)
DriveWait(h, p) == ~NoDriveWait /\ \E d \in Mem(p) : d \notin Persist \/ (~MissingNoWait /\ ~ReachD(h, d))
(* A planned move's take goes on without the waits until it finds a     *)
(* member it preempted in this takeover held by another, or unreserved: *)
(* the shortcut is then spent for the rest of the takeover, holding every *)
(* member again included, and it goes on with the waits (12.1; argument *)
(* W2; review 6, X1). It finds that out by its own reads: a scan, a read-back *)
(* (ReadBack) or the preempt that takes the member again (Pre, ReTake).  *)
NoWait(h, p) == ~tkWait[h][p]
(* In contact over a network a head is alive by the network (10.5), so   *)
(* the landings are not needed (review 7, N7).                            *)
Feasible(h, p) ==
  \/ net /\ Agent(Peer(h))
  \/ \A e \in pubs[h][p] \cup {rw[h][p]} : e.v > 0 => e.w \cap SetOf(p) \cap Reached(h, p) # {}
RegG(h, p, d) ==
  /\ Agent(h) /\ BootOK(h) /\ ReachD(h, d) /\ tk[h][p] \in {"claimed", "own"} /\ d \in Mem(p) /\ h \notin regs[d]
  /\ p \notin pend[h] /\ p \notin ended[h]
  (* Step 2a before any drive is touched, on every route (review 6, M10). *)
  /\ rw[h][p].w # {} /\ Req(h, p) \subseteq Reached(h, p)
  /\ \/ NoWait(h, p) \/ NoAddrWait \/ ~DriveWait(h, p)
     \/ Expired(h, p) \/ (took[h] \cap Mem(p) # {} /\ ContactOK(h, p))   \* as in PreG
  /\ rec[h][p].owner = h
  (* An own start registers on and preempts a key the peer left, on its  *)
  (* fresh report that it holds no copy or job (9.5, 15.2; found by the   *)
  (* settle runs, 2026-12-18: the peer, letting go instead, could not     *)
  (* reach the drive, and the pool stayed down with both heads in contact). *)
  /\ tk[h][p] = "own" => OwnOK(h, p)
  (* The generation floor before a key goes on, as in PreG (review 25,   *)
  (* AA5): a claimed take does not register beside a peer key at its own *)
  (* generation or above.                                                  *)
  /\ (tk[h][p] = "claimed" /\ resv[d] = Peer(h)) => kg[d] < rec[h][p].n
  (* Feasibility before any key goes on, not only at the first preempt:   *)
  (* a registration is itself a writable key (review 7, N7).              *)
  /\ (took[h] \cap Mem(p) = {} \/ tk[h][p] = "own") => Feasible(h, p) /\ MajFresh(h)   \* own: every gain (review 29, AE9)
  /\ ~AbandonWhy(h, p)   \* nothing more once retirement is due (review 30, AF9)
Reg(h, p, d) ==
  /\ RegG(h, p, d)
  /\ regs' = [regs EXCEPT ![d] = @ \cup {h}]
  (* Registering again on a member it took: it lost that member, so the   *)
  (* shortcut is spent; and any read of the member made before a command  *)
  (* this head sends it is no longer the one to rely on (8.4; review 7).  *)
  /\ tkWait' = IF tk[h][p] = "claimed" /\ Spent(h, d) THEN [tkWait EXCEPT ![h][p] = TRUE] ELSE tkWait
  /\ rb' = [rb EXCEPT ![h] = @ \ Cmd(p, d)]
  /\ UNCHANGED <<up, hung, net, path, encl, resv, kg, imported, pend, susp, addr, rec, blk,
                 tk, met, seenAgo, aliveAgo, unseen, guest, fcopy, faults, beat, scanned, quiet, shown, moved, covered, based, took, miss, rset, bbase, expd, rw, pubs, bwd, rcv, ackw, pv, wsince, cut, ep>>
PreG(h, p, d) ==
  /\ Agent(h) /\ BootOK(h) /\ ReachD(h, d) /\ tk[h][p] \in {"claimed", "own"} /\ d \in Mem(p) /\ h \in regs[d]
  /\ p \notin pend[h] /\ p \notin ended[h]
  /\ rec[h][p].owner = h
  /\ rw[h][p].w # {} /\ Req(h, p) \subseteq Reached(h, p)
  /\ tk[h][p] = "own" => OwnOK(h, p)   \* as in RegG (9.5)
  (* 11.2 (review 23, I4): a claimed take never preempts a key of the     *)
  (* peer's at its own generation or above: its record lags. An own start *)
  (* rests on the peer's fresh answer instead (9.5; review 24, Z1).       *)
  /\ (tk[h][p] = "claimed" /\ resv[d] = Peer(h)) => kg[d] < rec[h][p].n
  (* A take that rests on silence is still valid at its first preempt (11.2; *)
  (* argument W5); a spent shortcut goes on with the waits (W2).           *)
  (* The first preempt is this takeover's own, whatever it held before   *)
  (* (a reservation kept across a restart is not one; review 6, X3).      *)
  (* The first preempt only where h could then be alive on the pool: a   *)
  (* reachable set drive of every report the peer may hold (10.7; review  *)
  (* 6, M1, M7): otherwise it reports and waits,                          *)
  (* and costs its other pools nothing.                                    *)
  /\ (took[h] \cap Mem(p) = {} \/ tk[h][p] = "own") => Feasible(h, p) /\ MajFresh(h)   \* own: every gain (review 29, AE9)
  /\ ~AbandonWhy(h, p)   \* nothing more once retirement is due (review 30, AF9)
  /\ (tk[h][p] = "claimed" /\ (tkWait[h][p] \/ Spent(h, d))) =>
        /\ took[h] \cap Mem(p) = {} => (seenAgo[h][p] >= H /\ Fresh(h, p))
        (* Step 2's wait is met by the peer's fresh report too, once the   *)
        (* first preempt is made (11.2 step 7: "the wait of this step and  *)
        (* of steps 2 and 6"; found by the settle runs, 2026-12-17: a peer *)
        (* back and talking otherwise left the take half done for ever).  *)
        /\ NoAddrWait \/ ~DriveWait(h, p) \/ Expired(h, p)
           \/ (took[h] \cap Mem(p) # {} /\ ContactOK(h, p))
Pre(h, p, d) ==
  /\ PreG(h, p, d)
  /\ tkWait' = IF tk[h][p] = "claimed" /\ Spent(h, d) THEN [tkWait EXCEPT ![h][p] = TRUE] ELSE tkWait
  (* only a real preempt of the peer's key counts as the take's first one; *)
  (* a change of its own key is work but displaces nobody (review 24, Z3)  *)
  (* Only a displacement of the peer counts (review 25, AA5): a free      *)
  (* reservation taken displaced nobody, so a sign of the peer still ends *)
  (* the take.                                                             *)
  (* An own start's first displacement counts too (review 28, AD10): it *)
  (* brings the landing duty (WPools); the silence tests stay keyed to   *)
  (* "claimed".                                                          *)
  /\ took' = IF tk[h][p] \in {"claimed", "own"} /\ resv[d] = Peer(h) THEN [took EXCEPT ![h] = @ \cup {d}] ELSE took
  /\ regs' = [regs EXCEPT ![d] = {h}] /\ resv' = [resv EXCEPT ![d] = h]
  /\ kg' = [kg EXCEPT ![d] = rec[h][p].n]   \* the key carries the generation (decision 38)
  /\ moved' = IF resv[d] # h THEN [moved EXCEPT ![Peer(h)][d] = TRUE] ELSE moved   \* a new holder is a sign of life (10.3)
  /\ guest' = [guest EXCEPT ![h] = @ \ {d}]   \* only its own mark: the peer's ends by the peer's own read (K11)
  /\ UNCHANGED <<susp, up, hung, net, path, encl, imported, pend, addr, rec, blk, tk,
                 met, seenAgo, aliveAgo, fcopy, faults, beat, scanned, quiet, shown, unseen, covered, based, miss, rset, bbase, expd, rw, pubs, bwd, rcv, ackw, pv, wsince, cut, ep>>
  /\ rb' = [rb EXCEPT ![h] = @ \ Cmd(p, d)]
(* The agent queues the import only while alive (10.5), after reading    *)
(* every member back (8.4). The middleware runs it later.                *)
ImportG(h, p) ==
  /\ Settled(h)
  /\ Agent(h) /\ BootOK(h) /\ tk[h][p] \in {"claimed", "own"} /\ rec[h][p].owner = h
  /\ p \notin pend[h] /\ p \notin imported[h]
  /\ ~Disp(h, p)
  /\ GuestFree(h, p)              \* no import while a guest key may be out on p (review 4, U4)
  /\ p \notin ended[h]
  /\ Alive(h) \/ NoLiveness
  /\ tk[h][p] = "own" => OwnOK(h, p)
  /\ NoReadBack \/ ReadAll(h, p)
  (* Newest data: h reaches every drive of the list it holds, and of the  *)
  (* lists its peer may hold (11.2, step 2a; the user's decision of       *)
  (* 2026-12-11; review 5, L1). A pool with no list is unknown, never     *)
  (* empty (L7).                                                           *)
  /\ rw[h][p].w # {} /\ Req(h, p) \subseteq Reached(h, p)
  (* Two visible periods writing for this pool (review 6, M1).            *)
  /\ NoQuiet \/ wsince[h][p] >= 2
  (* A take that rests on silence waits for the old head's deadline      *)
  (* before the import wherever a wait is owed now: a member lost after   *)
  (* its first preempt owes it as one missing from the start does (11.2,  *)
  (* step 6; review of 2026-12-09, G1).                                   *)
  /\ (tk[h][p] = "claimed" /\ tkWait[h][p] /\ ~LateMissNoWait) =>
        NoAddrWait \/ ~DriveWait(h, p) \/ Waited(h, p)
Import(h, p) ==
  /\ ImportG(h, p)
  /\ pend' = [pend EXCEPT ![h] = @ \cup {p}] /\ rb' = [rb EXCEPT ![h] = @ \ Mem(p)]
  /\ miss' = [miss EXCEPT ![h] = (@ \ Mem(p)) \cup (Mem(p) \ Reached(h, p))]
  /\ UNCHANGED <<up, hung, net, path, encl, regs, resv, kg, imported, susp, addr, rec, blk,
                 tk, tkWait, met, seenAgo, aliveAgo, unseen, guest, fcopy, faults, beat, scanned, quiet, shown, moved, covered, based, took, rset, bbase, expd, rw, pubs, bwd, rcv, ackw, pv, wsince, cut, ep>>
(* The job runs, agent or not; it opens the pool if a member takes this   *)
(* head's writes. If the takeover was abandoned meanwhile, the pool is    *)
(* imported all the same, and exported later.                             *)
(* The job opens the pool only with every drive of the list writable:   *)
(* it checks the devices it is given before ZFS writes (11.2, step 2a;    *)
(* review of 2026-12-11, K4). Otherwise it fails.                         *)
JobW(h, p) == rw[h][p].w # {} /\ Req(h, p) \subseteq {d \in Mem(p) : CanWrite(h, d)}
ImportDoneG(h, p) ==
  /\ up[h] /\ p \in pend[h]
  /\ JobW(h, p)
ImportDone(h, p) ==
  /\ ImportDoneG(h, p)
  /\ imported' = [imported EXCEPT ![h] = @ \cup {p}]
  /\ pend' = [pend EXCEPT ![h] = @ \ {p}]
  /\ susp' = [susp EXCEPT ![h] = @ \ {p}]
  /\ tk' = [tk EXCEPT ![h][p] = CASE @ = "own" -> "ownImported"
                                  [] @ = "claimed" -> "imported"
                                  [] OTHER -> @]
  (* Every open makes a fresh report of its own, a same-author reopen    *)
  (* included (10.7; review 7, N1; review 8, O1).                         *)
  /\ LET e == [v |-> pv[p] + 1, w |-> {d \in Mem(p) : CanWrite(h, d)}, a |-> h] IN
     /\ rw' = [rw EXCEPT ![h][p] = e]
     /\ pubs' = [pubs EXCEPT ![h][p] = @ \cup {e}]
     (* The open decides which members it ran without (11.2): a member it *)
     (* wrote is no longer one it imported without, so a peer key there  *)
     (* stops it (9.3) and the address rests on it (review 25, AA18).    *)
     /\ miss' = [miss EXCEPT ![h] = @ \ e.w]
  (* The address rests on reads made after the open (review 27, AC10: a  *)
  (* shelf reset between a pending read-back and the open left the reads *)
  (* standing).                                                           *)
  /\ rb' = [rb EXCEPT ![h] = @ \ Mem(p)]
  /\ pv' = [pv EXCEPT ![p] = @ + 1]
  /\ UNCHANGED <<up, hung, net, path, encl, regs, resv, kg, addr, rec, blk, tkWait,
                 met, seenAgo, aliveAgo, unseen, guest, fcopy, faults, beat, scanned, quiet, shown, moved, covered, based, took, rset, bbase, expd, bwd, rcv, ackw, wsince, cut, ep>>
(* The job fails for certain: a drive of the lists it must reach does   *)
(* not take this head's writes (JobW false), whatever the others do.     *)
ImportFail(h, p) ==
  /\ up[h] /\ p \in pend[h]
  /\ ~JobW(h, p)
  /\ pend' = [pend EXCEPT ![h] = @ \ {p}]
  /\ UNCHANGED <<up, hung, net, path, encl, regs, resv, kg, imported, susp, addr, rec, blk,
                 tk, tkWait, met, seenAgo, aliveAgo, unseen, guest, fcopy, faults, beat, scanned, quiet, shown, moved, covered, based, took, rb, miss, rset, bbase, expd, rw, pubs, bwd, rcv, ackw, pv, wsince, cut, ep>>
RaiseG(h, p) ==
  /\ Settled(h)
  /\ NoQuiet \/ wsince[h][p] >= 2     \* visible writing for this pool (review 6, M1)
  /\ Agent(h) /\ (Alive(h) \/ NoLiveness)
  /\ tk[h][p] \in {"imported", "ownImported"} /\ rec[h][p].owner = h /\ p \notin susp[h]
  /\ tk[h][p] = "ownImported" => OwnOK(h, p)
  (* Review 17, C10: the confirmation is journaled before it is broadcast *)
  (* (11.2 step 2a), so a head whose boot disk broke after queuing holds  *)
  (* its unconfirmed copy, reported, until the disk works (18.6).         *)
  /\ BootOK(h)
  /\ ~Disp(h, p)
  /\ NoWait(h, p) \/ NoAddrWait \/ Waited(h, p)
  /\ GuestFree(h, p)              \* no gain of p while a guest key may be out on p (13.2; L12)
  /\ NoReadBack \/ ReadServe(h, p)   \* the fence read back before the address (argument W3)
Raise(h, p) ==
  /\ RaiseG(h, p)
  /\ addr' = [addr EXCEPT ![h] = @ \cup {p}] /\ rb' = [rb EXCEPT ![h] = @ \ Mem(p)]
  /\ tk' = [tk EXCEPT ![h][p] = "idle"] /\ took' = [took EXCEPT ![h] = @ \ Mem(p)]
  /\ UNCHANGED <<up, hung, net, path, encl, regs, resv, kg, imported, pend, susp, rec, blk,
                 tkWait, met, seenAgo, aliveAgo, unseen, guest, fcopy, faults, beat, scanned, quiet, shown, moved, covered, based, miss, rset, bbase, expd, rw, pubs, bwd, rcv, ackw, pv, wsince, cut, ep>>
(* A takeover is abandoned when its record no longer names this head, or  *)
(* (by silence, before its first preempt) when it sees a sign of life.    *)
(* It removes its key from members it does not hold (11.6); one it cannot *)
(* reach stays marked on its boot disk and comes off once reached, so an *)
(* ended takeover does not hold the pool while a member is out of reach   *)
(* (review of 2026-12-11, J8).                                             *)

(* 8.6 step 2 (review 28, AD6): the holder reasserts a member found     *)
(* without its reservation at once, with no peer answer, when it reads   *)
(* blocks there and the peer's names no claim on the pool newer than the *)
(* holder's entry: a taker writes its claim before it touches a drive.   *)
(* A per-pool approximation (review 29, AE5; review 30, AF15): the peer *)
(* block is its latest, wherever written, so it can miss a claim forced  *)
(* on this member or show one written elsewhere. Not credited as         *)
(* evidence of the per-drive rule (section 20; todo.md).                 *)
BlockClean(h, p, d) == BlkR(h, d) /\ ~Newer(blk[Peer(h)][p], rec[h][p])
(* 9.2 / 14.3: the owner by its record re-reserves an unreserved member,  *)
(* on the peer's fresh report that it does not hold the pool (15.2), or   *)
(* by the blocks (8.6 step 2).                                             *)
ReReg(h, p, d) ==
  /\ Agent(h) /\ BootOK(h) /\ ReachD(h, d) /\ d \in Mem(p) /\ rec[h][p].owner = h
  /\ (OwnOK(h, p) \/ BlockClean(h, p, d))
  (* BootOK: 18.6's key-change guard (review 24, Z6; review 25, AA4: it was *)
  (* written as a line comment that swallowed the guards after it).        *)
  /\ ~Disp(h, p)                      \* no write access restored under a duty to dispose (review 11, R6)
  /\ p \in imported[h] /\ resv[d] = None /\ h \notin regs[d]
  /\ regs' = [regs EXCEPT ![d] = @ \cup {h}] /\ rb' = [rb EXCEPT ![h] = @ \ Cmd(p, d)]
  /\ UNCHANGED <<up, hung, net, path, encl, resv, kg, imported, pend, susp, addr, rec, blk,
                 tk, tkWait, met, seenAgo, aliveAgo, unseen, guest, fcopy, faults, beat, scanned, quiet, shown, moved, covered, based, took, miss, rset, bbase, expd, rw, pubs, bwd, rcv, ackw, pv, wsince, cut, ep>>
ReTake(h, p, d) ==
  /\ Agent(h) /\ BootOK(h) /\ ReachD(h, d) /\ d \in Mem(p) /\ rec[h][p].owner = h
  /\ (OwnOK(h, p) \/ BlockClean(h, p, d))
  (* BootOK: 18.6's key-change guard (review 24, Z6; review 25, AA4: it was *)
  (* written as a line comment that swallowed the guards after it).        *)
  /\ ~Disp(h, p)                      \* no write access restored under a duty to dispose (review 11, R6)
  /\ p \in imported[h] /\ resv[d] = None /\ h \in regs[d]
  /\ regs' = [regs EXCEPT ![d] = {h}] /\ resv' = [resv EXCEPT ![d] = h]
  /\ kg' = [kg EXCEPT ![d] = rec[h][p].n]   \* the key carries the generation (decision 38)
  /\ moved' = IF resv[d] # h THEN [moved EXCEPT ![Peer(h)][d] = TRUE] ELSE moved   \* a new holder is a sign of life (10.3)
  /\ guest' = [guest EXCEPT ![h] = @ \ {d}]   \* only its own mark: the peer's ends by the peer's own read (K11)
  /\ tkWait' = IF tk[h][p] \in {"claimed", "imported"} /\ Spent(h, d) THEN [tkWait EXCEPT ![h][p] = TRUE] ELSE tkWait
  /\ rb' = [rb EXCEPT ![h] = @ \ Cmd(p, d)]
  /\ miss' = [miss EXCEPT ![h] = @ \ {d}]   \* the exception ends on either recovery (review 21, G2)
  /\ UNCHANGED <<susp, up, hung, net, path, encl, imported, pend, addr, rec, blk, tk,
                 met, seenAgo, aliveAgo, fcopy, faults, beat, scanned, quiet, shown, unseen, covered, based, took, rset, bbase, expd, rw, pubs, bwd, rcv, ackw, pv, wsince, cut, ep>>

(* 8.4: h reads one member's reservation back: its own alone, or not.   *)
(* Read while a takeover is under way or the pool is imported. A member *)
(* taken in this takeover and found held by another spends a move's      *)
(* shortcut (12.1).                                                       *)
ReadBack(h, d) ==
  /\ Agent(h) /\ ReachD(h, d)
  /\ tk[h][PoolOf(d)] # "idle" \/ PoolOf(d) \in imported[h]
  (* A key of its own counts whatever its generation (review 24, Z2, Z3: *)
  (* requiring the current one left an open copy unable to finish when a *)
  (* member came back with its own older key; since I5 no rule reads a   *)
  (* holder's own generation).                                           *)
  (* Before the open the key must carry the attempt's generation (review  *)
  (* 26, AB8: a head taking back on the word found its own old keys and   *)
  (* changed none); after it, any generation of its own (Z2).              *)
  /\ LET ok == /\ resv[d] = h /\ regs[d] = {h}
               /\ PoolOf(d) \in imported[h] \cup pend[h] \/ kg[d] = rec[h][PoolOf(d)].n IN
     /\ rb' = [rb EXCEPT ![h] = IF ok THEN @ \cup {d} ELSE @ \ {d}]
     /\ tkWait' = IF Spent(h, d) /\ tk[h][PoolOf(d)] \in {"claimed", "imported"}
                  THEN [tkWait EXCEPT ![h][PoolOf(d)] = TRUE] ELSE tkWait
  /\ \/ <<rb', tkWait'>> # <<rb, tkWait>>
     \/ PoolOf(d) \in imported[h] \ disp[h] /\ PeerKey(h, d)   \* review 22, H11
  /\ UNCHANGED <<up, hung, net, path, encl, regs, resv, kg, imported, pend, susp, addr, rec, blk,
                 tk, met, seenAgo, aliveAgo, unseen, guest, fcopy, faults, beat, scanned, quiet, shown, moved, covered, based, took, miss, rset, bbase, expd, rw, pubs, bwd, rcv, ackw, pv, wsince, cut, ep>>
DispNext ==
  disp' = [h \in Heads |->
            {p \in Pools : up'[h]
                           /\ \/ /\ tk'[h][p] # "idle"
                                 /\ (p \in disp[h]
                                     \/ (tk[h][p] # "idle" /\ (p \in pend[h] \cup imported[h])
                                         /\ AbandonWhy(h, p)))
                              \/ /\ p \in imported'[h]
                                 /\ \/ p \in disp[h]
                                    \/ /\ p \in imported[h] /\ KeySeen(h, p)
                                       (* the step is a read of the holders *)
                                       (* (review 21, G6)                    *)
                                       /\ (Scan(h) \/ KeyGone(h, p))
                                    \/ /\ p \in imported[h]
                                       /\ \E d \in Mem(p) : ReadBack(h, d) /\ PeerKey(h, d)
                                    (* Any reason KeyGone acted on is kept   *)
                                    (* to the export (review 26, AB4): a   *)
                                    (* path lost after the read erases it. *)
                                    \/ p \in imported[h] /\ KeyGone(h, p)}]


(* ZFS suspends a pool when it next writes and no member takes the write; *)
(* an idle pool may not write for a long while, so this may never happen. *)
Suspend(h, p) ==
  /\ up[h] /\ p \in imported[h] /\ p \notin susp[h]
  /\ \A d \in Mem(p) : ~CanWrite(h, d)
  /\ susp' = [susp EXCEPT ![h] = @ \cup {p}]
  /\ UNCHANGED <<up, hung, net, path, encl, regs, resv, kg, imported, pend, addr, rec, blk,
                 tk, tkWait, met, seenAgo, aliveAgo, unseen, guest, fcopy, faults, beat, scanned, quiet, shown, moved, covered, based, took, rb, miss, rset, bbase, expd, rw, pubs, bwd, rcv, ackw, pv, wsince, cut, ep>>

(* An attempt with a job queued or a copy open is not given up here: the  *)
(* hold stays until the job has failed for certain, or the copy is        *)
(* exported by AbandonOpen (review 9, P10; review 8, O11).                *)
Abandon(h, p) ==
  /\ Agent(h)
  /\ tk[h][p] \in {"moving", "claimed", "own"} /\ p \notin pend[h] \cup imported[h]
  /\ Disp(h, p)
  /\ tk' = [tk EXCEPT ![h][p] = "idle"] /\ took' = [took EXCEPT ![h] = @ \ Mem(p)]
  (* An abandoned attempt keeps no credit (review 7, N2).                 *)
  /\ wsince' = [wsince EXCEPT ![h][p] = 0] /\ ep' = [ep EXCEPT ![h] = @ \ {p}]
  /\ regs' = IF KeepStrayKeys THEN regs
             ELSE [d \in Drives |-> IF d \in Mem(p) /\ resv[d] # h /\ ReachD(h, d)
                                    THEN regs[d] \ {h} ELSE regs[d]]
  /\ miss' = IF KeepStrayKeys THEN miss
             ELSE [miss EXCEPT ![h] = @ \cup {d \in Mem(p) : h \in regs[d] /\ resv[d] # h
                                                              /\ ~ReachD(h, d)}]
  /\ UNCHANGED <<up, hung, net, path, encl, resv, kg, imported, pend, susp, addr,
                 rec, blk, tkWait, met, seenAgo, aliveAgo, unseen, guest, fcopy, faults, beat, scanned, quiet, shown, moved, covered, based, rb, rset, bbase, expd, rw, pubs, bwd, rcv, ackw, pv, cut>>

(* An open whose record no longer names this head (a competing claim     *)
(* merged in when contact returned), a takeover's or its own pool's      *)
(* start (15.2): it exports the copy, never raising the address (11.6;   *)
(* review 6, M12; review 7, N8). The export writes, so it needs a member *)
(* it can write and a copy ZFS has not suspended; a suspended copy stays *)
(* imported, held and reported, until a person or a restart ends it. The *)
(* final list is made first (Reported), and the stray keys go as Export  *)
(* removes them (8.8).                                                   *)
AbandonOpen(h, p) ==
  /\ Agent(h) /\ tk[h][p] \in {"imported", "ownImported"} /\ Disp(h, p)
  /\ p \notin addr[h] /\ p \notin susp[h] /\ ~Stale(h, p)
  /\ \E d \in Mem(p) : CanWrite(h, d)
  /\ imported' = [imported EXCEPT ![h] = @ \ {p}]
  /\ fcopy' = [fcopy EXCEPT ![h] = @ \ {p}]
  /\ tk' = [tk EXCEPT ![h][p] = "idle"] /\ took' = [took EXCEPT ![h] = @ \ Mem(p)]
  /\ regs' = IF KeepStrayKeys THEN regs
             ELSE [d \in Drives |-> IF d \in Stray(h, p) /\ ReachD(h, d)
                                    THEN regs[d] \ {h} ELSE regs[d]]
  /\ miss' = [miss EXCEPT ![h] = (@ \ Mem(p))
                 \cup (IF KeepStrayKeys THEN {} ELSE {d \in Stray(h, p) : ~ReachD(h, d)})]
  /\ wsince' = [wsince EXCEPT ![h][p] = 0] /\ ep' = [ep EXCEPT ![h] = @ \ {p}]
  /\ UNCHANGED <<up, hung, net, path, encl, resv, kg, pend, susp, addr,
                 rec, blk, tkWait, met, seenAgo, aliveAgo, unseen, guest, faults, beat, scanned, quiet, shown, moved, covered, based, rb, rset, bbase, expd, rw, pubs, bwd, rcv, ackw, pv, cut>>

(* ---- Faults and repairs ---- *)
Fault == faults < MaxFaults
(* In a scenario run the event is allowed whatever FaultKinds says; the  *)
(* live faults after it are limited to FaultKinds and FaultRounds.       *)
(* Review 17, C12: in settle runs (Eager) every live fault and every     *)
(* repair leaves Settle quiet rounds before the round limit, so every   *)
(* branch that reaches it is judged by Settles. Safety runs are not       *)
(* limited.                                                               *)
Settle == 8
Early == ~ev \/ ~Eager \/ MaxTicks = 0 \/ tcount + Settle <= MaxTicks
FaultOf(k) == (k \in FaultKinds \/ ~ev) /\ Fault /\ Early
  /\ (~ev \/ FaultRounds = {} \/ tcount \in FaultRounds)
(* A restart ends every queued job and every copy in the kernel.          *)
CrashEffects(h) ==
  /\ up' = [up EXCEPT ![h] = FALSE] /\ hung' = [hung EXCEPT ![h] = FALSE]
  /\ imported' = [imported EXCEPT ![h] = {}] /\ susp' = [susp EXCEPT ![h] = {}]
  /\ pend' = [pend EXCEPT ![h] = {}] /\ fcopy' = [fcopy EXCEPT ![h] = {}]
  /\ addr' = [addr EXCEPT ![h] = {}]
  /\ tk' = [tk EXCEPT ![h] = [p \in Pools |-> "idle"]]
  /\ took' = [took EXCEPT ![h] = {}] /\ rb' = [rb EXCEPT ![h] = {}]
  /\ miss' = [miss EXCEPT ![h] = {}] /\ expd' = [expd EXCEPT ![h] = {}]
  /\ UNCHANGED <<net, path, encl, regs, resv, kg, rec, blk, tkWait, met, seenAgo, aliveAgo,
                 unseen, guest, beat, scanned, quiet, shown, moved, covered, based, rset, bbase, rw, pubs, bwd, rcv, ackw, pv, wsince, cut, ep>>
Crash(h) == up[h] /\ FaultOf("crash") /\ CrashEffects(h) /\ faults' = faults + 1
(* The watchdog resets a head whose agent hung, or which stopped being    *)
(* alive while it holds a pool (imported or a job queued): an idle head   *)
(* keeps petting (10.5). Found 2026-12-11 by the progress check: resetting *)
(* idle heads too let the two reset each other in turn, neither serving.  *)
WatchdogReset(h) ==
  /\ ~NoLiveness /\ up[h] /\ (hung[h] \/ doom[h] \/ (Holding(h) /\ aliveAgo[h] >= L))
  /\ CrashEffects(h) /\ UNCHANGED faults
(* At boot, before TrueNAS's middleware runs, the boot fence removes this *)
(* head's key from every drive it reaches and does not hold (8.8, 15.1),  *)
(* a guest key included. A drive it cannot reach keeps the key, marked on *)
(* the boot disk (miss), and DropKey removes it once the drive is reached *)
(* (review of 2026-12-11, H3): the head starts without it. The mark is    *)
(* taken here from regs, the drives' own state; the agent knows it from    *)
(* its boot disk, where every register is recorded before it is sent.     *)
(* Mutant KeepStrayKeys: it does not, and no one else does either.        *)
(* Silence counts from the agent's start; its first read of each slot is  *)
(* the baseline.                                                          *)
(* 18.6 (the user's decision, 2026-12-18, review 17 C4): an agent that    *)
(* starts with an unwritable boot disk stays silent (no heartbeat, no    *)
(* answer, no watchdog pet) until the disk works: modelled as a frozen   *)
(* agent, which Unhang wakes only once the disk is mended. Its peer takes *)
(* its pools by silence.                                                  *)
Restart(h) ==
  /\ ~up[h] /\ Early
  /\ up' = [up EXCEPT ![h] = TRUE]
  /\ hung' = [hung EXCEPT ![h] = ~BootOK(h)]
  /\ quiet' = [quiet EXCEPT ![h] = 2]
  /\ regs' = IF KeepStrayKeys THEN regs
             ELSE [d \in Drives |-> IF resv[d] # h /\ ReachD(h, d) THEN regs[d] \ {h} ELSE regs[d]]
  /\ miss' = IF KeepStrayKeys THEN miss
             ELSE [miss EXCEPT ![h] = {d \in Drives : h \in regs[d] /\ resv[d] # h /\ ~ReachD(h, d)}]
  (* A guest key still out on a drive it cannot reach keeps its mark: it   *)
  (* gains nothing until that key is read back gone (13.2; review of      *)
  (* 2026-12-11, J8).                                                     *)
  /\ guest' = IF KeepStrayKeys THEN guest
              ELSE [guest EXCEPT ![h] = {d \in @ : ~ReachD(h, d)}]   \* kept until it reads the drive (K11)
  /\ met' = [met EXCEPT ![h] = FALSE]
  /\ seenAgo' = [seenAgo EXCEPT ![h] = [p \in Pools |-> 0]] /\ aliveAgo' = [aliveAgo EXCEPT ![h] = 0]
  /\ unseen' = [unseen EXCEPT ![h] = [d \in Drives |-> FALSE]]
  /\ moved' = [moved EXCEPT ![h] = [d \in Drives |-> FALSE]]
  /\ based' = [based EXCEPT ![h] = [d \in Drives |-> FALSE]]
  /\ bbase' = [bbase EXCEPT ![h] = [d \in Drives |-> FALSE]]
  /\ rset' = [rset EXCEPT ![h] = {}] /\ expd' = [expd EXCEPT ![h] = {}]
  /\ shown' = [shown EXCEPT ![h] = FALSE] /\ covered' = [covered EXCEPT ![h] = {}]
  /\ wsince' = [wsince EXCEPT ![h] = [p \in Pools |-> 0]] /\ ep' = [ep EXCEPT ![h] = {}]
  /\ UNCHANGED <<net, path, encl, resv, kg, imported, pend, susp, addr, rec, blk,
                 tk, tkWait, fcopy, faults, beat, scanned, took, rb, rw, pubs, bwd, rcv, ackw, pv, cut>>
Hang(h) ==
  /\ Agent(h) /\ FaultOf("hang") /\ hung' = [hung EXCEPT ![h] = TRUE] /\ faults' = faults + 1
  /\ tkWait' = [tkWait EXCEPT ![h] = [p \in Pools |-> @[p] \/ tk[h][p] \in {"claimed", "imported"}]]
  /\ UNCHANGED <<up, net, path, encl, regs, resv, kg, imported, pend, susp, addr, rec, blk,
                 tk, met, seenAgo, aliveAgo, unseen, guest, fcopy, beat, scanned, quiet, shown, moved, covered, based, took, rb, miss, rset, bbase, expd, rw, pubs, bwd, rcv, ackw, pv, wsince, cut, ep>>
(* A frozen agent with an unwritable boot disk wakes only once the disk   *)
(* works: that stands for the silent start above (a freeze and a broken  *)
(* boot disk together are outside the boot scenario's one live fault).   *)
Unhang(h) ==
  /\ up[h] /\ hung[h] /\ BootOK(h) /\ Early /\ hung' = [hung EXCEPT ![h] = FALSE]
  /\ quiet' = [quiet EXCEPT ![h] = 2] /\ shown' = [shown EXCEPT ![h] = FALSE]
  /\ UNCHANGED <<up, net, path, encl, regs, resv, kg, imported, pend, susp, addr, rec, blk,
                 tk, tkWait, met, seenAgo, aliveAgo, unseen, guest, fcopy, faults, beat, scanned, moved, covered, based, took, rb, miss, rset, bbase, expd, rw, pubs, bwd, rcv, ackw, pv, wsince, cut, ep>>
(* 10.5 (the user's decisions, 2026-12-22): an agent process that dies   *)
(* (a hang stands for it: no step, no pet) is restarted by systemd. The    *)
(* new process finds what the boot holds from the kernel, the interfaces  *)
(* and the journal. Over nothing held, or a steady hold (every imported   *)
(* pool served under its own record, its address up, nothing in flight;   *)
(* review 31, AG5), it runs the ordinary loop: its memory of the peer's  *)
(* blocks and counts and its round flags start afresh; records and lists  *)
(* come from its boot disk. Over a steady hold it first   *)
(* publishes its floor list for every pool it holds (18.6; review 31,    *)
(* AG1): the drives its live copy writes, as a new report, broadcast on  *)
(* half the drives; then it pets once alive by a sign of its own (fresh). *)
(* Unable to publish, or anything else held, it steps aside: no step here *)
(* and the old countdown (WatchdogReset) resets the host. Unhang is the   *)
(* same process waking. The model takes the publication as part of this  *)
(* step: a replacement that publishes a little later is the same.         *)
SteadyHold(h) ==
  /\ imported[h] # {} /\ addr[h] = imported[h]
  /\ pend[h] = {} /\ susp[h] = {} /\ fcopy[h] = {}
  /\ disp[h] = {} /\ took[h] = {} /\ \A p \in Pools : tk[h][p] = "idle"
  /\ \A p \in imported[h] : rec[h][p].owner = h
(* An own claim not yet brought to service (a take on the word recorded,  *)
(* its start not begun; review 32, AH7) is an attempt in flight. The test *)
(* is conservative: an old own entry for a pool this head does not serve  *)
(* also blocks the restart, which only removes behaviours.                *)
OpenClaim(h) == \E p \in Pools : rec[h][p].owner = h /\ rec[h][p].by = h /\ rec[h][p].n > 0
                                /\ p \notin addr[h]
NothingHeld(h) ==
  /\ imported[h] = {} /\ pend[h] = {} /\ addr[h] = {} /\ fcopy[h] = {}
  /\ disp[h] = {} /\ took[h] = {} /\ \A p \in Pools : tk[h][p] = "idle"
FloorRep(h, p) == [v |-> pv[p] + 1, w |-> NW(h, p), a |-> h]
FloorOK(h) == ~Broadcast \/ 2 * Cardinality(Landed(h)) >= Cardinality(Drives)
AgentRestart(h) ==
  /\ up[h] /\ hung[h] /\ BootOK(h) /\ Early
  /\ ~OpenClaim(h)
  /\ \/ SteadyHold(h) /\ FloorOK(h)
     \/ NothingHeld(h)
  /\ hung' = [hung EXCEPT ![h] = FALSE]
  /\ fresh' = [fresh EXCEPT ![h] = SteadyHold(h)] /\ doom' = [doom EXCEPT ![h] = FALSE]
  /\ kept' = [kept EXCEPT ![h] = IF SteadyHold(h) THEN 1 ELSE 0]
  /\ quiet' = [quiet EXCEPT ![h] = 2] /\ met' = [met EXCEPT ![h] = FALSE]
  /\ seenAgo' = [seenAgo EXCEPT ![h] = [p \in Pools |-> 0]]
  /\ unseen' = [unseen EXCEPT ![h] = [d \in Drives |-> FALSE],
                              ![Peer(h)] = [d \in Drives |-> @[d] \/ d \in Landed(h)]]
  /\ moved' = [moved EXCEPT ![h] = [d \in Drives |-> FALSE]]
  /\ based' = [based EXCEPT ![h] = [d \in Drives |-> FALSE]]
  /\ bbase' = [bbase EXCEPT ![h] = [d \in Drives |-> FALSE]]
  /\ rset' = [rset EXCEPT ![h] = {}] /\ expd' = [expd EXCEPT ![h] = {}]
  /\ shown' = [shown EXCEPT ![h] = FALSE] /\ covered' = [covered EXCEPT ![h] = {}]
  /\ beat' = [beat EXCEPT ![h] = FALSE] /\ scanned' = [scanned EXCEPT ![h] = FALSE]
  /\ wsince' = [wsince EXCEPT ![h] = [p \in Pools |-> 0]] /\ ep' = [ep EXCEPT ![h] = {}]
  /\ rb' = [rb EXCEPT ![h] = {}]
  (* The floor list (18.6, AG1): a new report per held pool, written with *)
  (* the block on the drives this head lands on (half the drives or more);*)
  (* the peer's strict-majority sweep meets it, so older lists, recorded  *)
  (* or not, bind this head no more.                                      *)
  /\ rw' = [rw EXCEPT ![h] = [p \in Pools |-> IF p \in imported[h] THEN FloorRep(h, p) ELSE @[p]]]
  /\ pubs' = [pubs EXCEPT ![h] = [p \in Pools |-> IF p \in imported[h] THEN {FloorRep(h, p)} ELSE @[p]]]
  /\ pv' = [p \in Pools |-> IF p \in imported[h] THEN pv[p] + 1 ELSE pv[p]]
  /\ bwd' = [bwd EXCEPT ![h] = [d \in Drives |->
               IF d \in Landed(h)
               THEN [p \in Pools |-> IF p \in imported[h] THEN FloorRep(h, p) ELSE @[d][p]]
               ELSE @[d]]]
  /\ UNCHANGED <<up, net, path, encl, regs, resv, kg, imported, pend, susp, addr, rec, blk,
                 tk, tkWait, aliveAgo, guest, fcopy, faults, took, miss,
                 rcv, ackw, cut, bootBad>>
NetCut == net /\ FaultOf("net") /\ net' = FALSE /\ faults' = faults + 1
  /\ UNCHANGED <<up, hung, path, encl, regs, resv, kg, imported, pend, susp, addr, rec, blk,
                 tk, tkWait, met, seenAgo, aliveAgo, unseen, guest, fcopy, beat, scanned, quiet, shown, moved, covered, based, took, rb, miss, rset, bbase, expd, rw, pubs, bwd, rcv, ackw, pv, wsince, cut, ep>>
NetHeal == ~net /\ Early /\ net' = TRUE
  /\ UNCHANGED <<up, hung, path, encl, regs, resv, kg, imported, pend, susp, addr, rec, blk,
                 tk, tkWait, met, seenAgo, aliveAgo, unseen, guest, fcopy, faults, beat, scanned, quiet, shown, moved, covered, based, took, rb, miss, rset, bbase, expd, rw, pubs, bwd, rcv, ackw, pv, wsince, cut, ep>>
(* A head loses its path to some drives (a cable or expander: all of     *)
(* them; a port or slot: some), one fault; each comes back on its own.   *)
PathCut(h, X) ==
  /\ h \in PathHeads
  /\ X # {} /\ X \subseteq path[h] /\ FaultOf("path") /\ faults' = faults + 1
  /\ path' = [path EXCEPT ![h] = @ \ X]
  /\ AcceptedWindow \/ ~ForeignWindow(path')
  /\ UNCHANGED <<susp, up, hung, net, encl, regs, resv, kg, imported, pend, addr, rec, blk,
                 tk, tkWait, met, seenAgo, aliveAgo, unseen, guest, fcopy, beat, scanned, quiet, shown, moved, covered, based, took, rb, miss, rset, bbase, expd, rw, pubs, bwd, rcv, ackw, pv, wsince, cut, ep>>
(* A drive dies: neither head reaches it, one fault. It may come back   *)
(* later, to either head (PathHeal), with the reservation it had.         *)
DriveDie(d) ==
  /\ DeadDrive /\ FaultOf("die") /\ faults' = faults + 1
  /\ \E h \in Heads : d \in path[h]
  /\ path' = [h \in Heads |-> path[h] \ {d}]
  /\ UNCHANGED <<susp, up, hung, net, encl, regs, resv, kg, imported, pend, addr, rec, blk,
                 tk, tkWait, met, seenAgo, aliveAgo, unseen, guest, fcopy, beat, scanned, quiet, shown, moved, covered, based, took, rb, miss, rset, bbase, expd, rw, pubs, bwd, rcv, ackw, pv, wsince, cut, ep>>
(* 9.2 (2026-12-09): a member h imported its pool without returns still  *)
(* carrying the peer's old key; h preempts it and reads it back later.    *)
(* Since 2026-12-21 (the user's decision) the key's generation, below h's *)
(* entry, shows it old: before, h waited for the peer's fresh report that *)
(* it does not hold the pool, and with the peer down the drive never came *)
(* back.                                                                  *)
ReclaimMissing(h, p, d) ==
  /\ Agent(h) /\ ReachD(h, d) /\ d \in Mem(p) /\ d \in miss[h]
  /\ ~Disp(h, p)                      \* no write access restored under a duty to dispose (review 11, R6)
  /\ rec[h][p].owner = h /\ p \in imported[h] /\ p \notin susp[h] /\ BootOK(h) /\ OldKey(h, d)   \* review 23, I4
  /\ regs' = [regs EXCEPT ![d] = {h}] /\ resv' = [resv EXCEPT ![d] = h]
  /\ kg' = [kg EXCEPT ![d] = rec[h][p].n]   \* the key carries the generation (decision 38)
  /\ moved' = [moved EXCEPT ![Peer(h)][d] = TRUE]
  /\ guest' = [guest EXCEPT ![h] = @ \ {d}]   \* only its own mark: the peer's ends by the peer's own read (K11)
  /\ miss' = [miss EXCEPT ![h] = @ \ {d}]
  /\ rb' = [rb EXCEPT ![h] = @ \ Cmd(p, d)]
  /\ UNCHANGED <<susp, up, hung, net, path, encl, imported, pend, addr, rec, blk, tk, tkWait,
                 met, seenAgo, aliveAgo, unseen, fcopy, faults, beat, scanned, quiet, shown, covered, based, took, rset, bbase, expd, rw, pubs, bwd, rcv, ackw, pv, wsince, cut, ep>>
PathHeal(h, d) ==
  /\ d \notin path[h] /\ Early /\ path' = [path EXCEPT ![h] = @ \cup {d}]
  /\ AcceptedWindow \/ ~ForeignWindow(path')
  /\ UNCHANGED <<up, hung, net, encl, regs, resv, kg, imported, pend, susp, addr, rec, blk,
                 tk, tkWait, met, seenAgo, aliveAgo, unseen, guest, fcopy, faults, beat, scanned, quiet, shown, moved, covered, based, took, rb, miss, rset, bbase, expd, rw, pubs, bwd, rcv, ackw, pv, wsince, cut, ep>>
(* The enclosure loses power: every drive keeps its reservation (a short *)
(* outage), or the drives outside Persist lose theirs. Not while a copy  *)
(* TrueNAS imported by itself is still there (section 20, exclusions).   *)
EnclOff(keep) ==
  /\ encl /\ FaultOf("encl") /\ faults' = faults + 1
  /\ encl' = FALSE
  /\ IF keep \/ Drives \subseteq Persist THEN UNCHANGED <<regs, resv, kg, guest>>
     ELSE /\ \A h \in Heads : fcopy[h] = {}
          /\ regs' = [d \in Drives |-> IF d \in Persist THEN regs[d] ELSE {}]
          /\ resv' = [d \in Drives |-> IF d \in Persist THEN resv[d] ELSE None]
          /\ UNCHANGED <<guest, kg>>
  /\ UNCHANGED <<up, hung, net, path, imported, pend, susp, addr, rec, blk, tk, tkWait,
                 met, seenAgo, aliveAgo, unseen, fcopy, beat, scanned, quiet, shown, moved, covered, based, took, rb, miss, rset, bbase, expd, rw, pubs, bwd, rcv, ackw, pv, wsince, cut, ep>>
EnclOn == ~encl /\ Early /\ encl' = TRUE
  /\ UNCHANGED <<up, hung, net, path, regs, resv, kg, imported, pend, susp, addr, rec, blk,
                 tk, tkWait, met, seenAgo, aliveAgo, unseen, guest, fcopy, faults, beat, scanned, quiet, shown, moved, covered, based, took, rb, miss, rset, bbase, expd, rw, pubs, bwd, rcv, ackw, pv, wsince, cut, ep>>
(* TrueNAS imports by itself (a person's Import; a boot import): forced,  *)
(* so it succeeds whenever every member takes this head's writes. Never  *)
(* served by Peapod. Not modelled in the windows section 21 accepts:     *)
(* while a member is unreserved, while this head is taking the pool over *)
(* (between its register and its preempt) or has a job queued for it,    *)
(* and while this head has a guest key on a member; nor while this head   *)
(* reaches a member its peer does not (2026-12-09): the peer may take or  *)
(* hold the pool without it, so nothing fences that member against this  *)
(* head, and section 21 accepts a person's Import there, warned.         *)
ForeignImport(h, p) ==
  /\ up[h] /\ FaultOf("import") /\ p \notin imported[h] /\ p \notin pend[h] /\ tk[h][p] = "idle"
  /\ AcceptedWindow \/ ~\E d \in Mem(p) : ReachD(h, d) /\ ~ReachD(Peer(h), d)
  /\ \A d \in Mem(p) : resv[d] # None /\ CanWrite(h, d) /\ d \notin guest[h]
  /\ imported' = [imported EXCEPT ![h] = @ \cup {p}]
  /\ fcopy' = [fcopy EXCEPT ![h] = @ \cup {p}]
  /\ faults' = faults + 1
  /\ UNCHANGED <<up, hung, net, path, encl, regs, resv, kg, pend, susp, addr, rec, blk, tk,
                 tkWait, met, seenAgo, aliveAgo, unseen, guest, beat, scanned, quiet, shown, moved, covered, based, took, rb, miss, rset, bbase, expd, rw, pubs, bwd, rcv, ackw, pv, wsince, cut, ep>>

(* A head's own protocol steps, faults and repairs left out (Eager).     *)
Busy(h) ==
  \/ DiskBeat(h) \/ Scan(h) \/ StopNotAlive(h) \/ WatchdogReset(h) \/ GuestOut(h)
  (* An answer through the drives is optional, not work left (review 17,  *)
  (* C12): with it, answering and removing the guest key could keep a     *)
  (* round from ever ending.                                              *)
  \/ \E d \in Drives : Evict(h, d) \/ DropKey(h, d)
  \/ \E p \in Pools :
       \/ KeyGone(h, p) \/ Export(h, p)
       \/ Suspend(h, p)
       \/ WordTake(h, p) \/ Report(h, p)
       \/ ClaimSilent(h, p) \/ TakeMoved(h, p) \/ ServeOwn(h, p)
       (* A job that cannot reach the drives it needs fails (found by the   *)
       (* settle runs, 2026-12-19: a queued job whose head then lost its    *)
       (* paths stayed queued for good).                                    *)
       \/ Import(h, p) \/ ImportDone(h, p) \/ ImportFail(h, p)
       \/ Raise(h, p) \/ Abandon(h, p) \/ AbandonOpen(h, p)
       \/ \E d \in Mem(p) : Reg(h, p, d) \/ ReReg(h, p, d) \/ ReTake(h, p, d)
                            \/ ReadBack(h, d) \/ ReclaimMissing(h, p, d)
                            (* a preempt of a drive it already holds alone only *)
                            (* undoes its own read-back: not work left (the     *)
                            (* planned-move settle run, 2026-12-17)             *)
                            \/ (Pre(h, p, d) /\ ~(resv[d] = h /\ regs[d] = {h} /\ kg[d] = rec[h][p].n))

(* 18.6: a head's boot disk stops taking writes (full, read-only,       *)
(* failing), one fault; it may be repaired (space freed, a disk replaced). *)
ActVarsNoFault == <<up, hung, net, path, encl, regs, resv, kg, imported, pend, susp, addr, rec, blk,
                    tk, tkWait, met, seenAgo, aliveAgo, unseen, guest, fcopy, beat, scanned,
                    quiet, shown, moved, covered, based, took, rb, miss, rset, bbase, expd, bwd, rcv, ackw,
                    wsince, cut, ep, rw, pubs, pv>>
BootBreak(h) ==
  /\ up[h] /\ BootOK(h) /\ FaultOf("boot") /\ faults' = faults + 1
  /\ bootBad' = bootBad \cup {h} /\ UNCHANGED ActVarsNoFault
BootFix(h) ==
  /\ ~BootOK(h) /\ Early /\ bootBad' = bootBad \ {h} /\ UNCHANGED <<faults>> /\ UNCHANGED ActVarsNoFault

ActCore ==
  \/ NetBeat \/ NetCut \/ NetHeal \/ EnclOn \/ \E d \in Drives : DriveDie(d)
  \/ \E k \in EnclKeeps : EnclOff(k)
  \/ \E h \in Heads :
       \/ DiskBeat(h) \/ Scan(h) \/ StopNotAlive(h) \/ WatchdogReset(h)
       \/ Crash(h) \/ Restart(h) \/ Hang(h) \/ Unhang(h) \/ GuestOut(h)
       \/ \E X \in SUBSET Drives : PathCut(h, X)
       \/ \E d \in Drives : PathHeal(h, d) \/ Answer(h, d) \/ Evict(h, d) \/ DropKey(h, d)
       \/ \E p \in Pools :
            \/ KeyGone(h, p) \/ Export(h, p)
            \/ Suspend(h, p)
            \/ Move(h, p) \/ WordTake(h, p)
            \/ ClaimSilent(h, p) \/ TakeMoved(h, p) \/ ServeOwn(h, p)
            \/ Import(h, p) \/ ImportDone(h, p) \/ ImportFail(h, p)
            \/ Raise(h, p) \/ Abandon(h, p) \/ AbandonOpen(h, p) \/ ForeignImport(h, p)
            \/ Report(h, p)
            \/ \E d \in Mem(p) : Reg(h, p, d) \/ Pre(h, p, d)
                                 \/ ReReg(h, p, d) \/ ReTake(h, p, d)
                                 \/ ReadBack(h, d) \/ ReclaimMissing(h, p, d)

Act ==
  /\ \/ ActCore /\ UNCHANGED bootBad
     \/ \E h \in Heads : BootBreak(h) \/ BootFix(h)
Step == Tick \/ Act

(* History for the claims only (no action reads it): a member h took in  *)
(* its current takeover of p has since been held by another or by none.  *)
LostNext ==
  lost' = [h \in Heads |->
            {p \in Pools : tk'[h][p] # "idle"
                           /\ (p \in lost[h] \/ \E d \in took[h] \cap Mem(p) : resv[d] = h /\ resv'[d] # h)}]
(* The agent notes a sign of life seen by a takeover that rests on       *)
(* silence and has preempted nothing yet: that takeover is over (11.2).  *)
(* It registers, preempts and imports no more; only abandoning ends it,  *)
(* and a later takeover needs a new claim (review 7, Y1). A restart       *)
(* forgets it.                                                            *)
(* A takeover that has preempted a member is over, too, when a period    *)
(* ends with its head not alive (10.5): a head silent that long may have *)
(* been taken over meanwhile by its peer, whose silence count is longer  *)
(* (*L* below *H*), and its old steps would undo that takeover's fence    *)
(* (found by MC_shared_persist, 2026-12-08). Mutant LapseGoesOn: it      *)
(* goes on.                                                               *)
EndNext(tick) ==
  ended' = [h \in Heads |->
             {p \in Pools : up'[h] /\ tk[h][p] = "claimed" /\ tk'[h][p] = "claimed"
                           /\ (p \in ended[h]
                               \/ (p \in bySil[h] /\ took[h] \cap Mem(p) = {}   \* review 30, AF10
                                   /\ seenAgo'[h][p] < seenAgo[h][p])
                               \/ (tick /\ ~LapseGoesOn /\ took[h] \cap Mem(p) # {}
                                   /\ aliveAgo'[h] >= L)   \* on the tick reaching L (review 26, AB9)
                               (* A peer key at its generation or above,  *)
                               (* read before the open, is kept (review   *)
                               (* 26, AB8): losing the drive again erases *)
                               (* nothing.                                 *)
                               \/ (p \notin imported[h] \cup pend[h]
                                   /\ \E d \in Mem(p) : ReachD(h, d) /\ resv[d] = Peer(h)
                                                        /\ kg[d] >= rec[h][p].n)
                               (* Review 12, Y6: a failed pass seen before   *)
                               (* the open ends the attempt for good; a later *)
                               (* tick that clears scanned does not undo it. *)
                               (* Review 13, T12: only what a scan observed   *)
                               (* is latched; an unobserved path loss is not. *)
                               \/ (tkWait[h][p] /\ scanned[h] /\ p \notin covered[h]))}]
(* Scenario runs (the user's decision, 2026-12-15): the run starts from   *)
(* the healthy state and its first step is the scenario's event, made by *)
(* the model's own fault action on A (or the network, a drive, the       *)
(* shelf), so every state is one an ordinary run reaches; the reaction   *)
(* then runs for at most MaxTicks rounds, with the remaining faults live. *)
Event ==
  CASE Scenario = "crash" -> Crash("a")
    [] Scenario = "hang"  -> Hang("a")
    [] Scenario = "net"   -> NetCut
    [] Scenario = "path"  -> \E X \in SUBSET Drives : PathCut("a", X)
    [] Scenario = "pathb" -> \E X \in SUBSET Drives : PathCut("b", X)   \* the idle head's path
    [] Scenario = "die"   -> \E d \in Drives : DriveDie(d)
    [] Scenario = "encl"  -> \E k \in EnclKeeps : EnclOff(k)
    [] Scenario = "move"  -> MoveClaim("b", "p1")     \* a planned move of A's pool to B (S1)
    [] Scenario = "boot"  -> BootBreak("a")           \* A's boot disk cannot be written (18.6)
    [] OTHER -> FALSE

Stage2Next ==
  stage2' = IF Scenario # "none" /\ faults' > faults
            THEN IF "p1" \in addr["b"] THEN "served" ELSE tk["b"]["p1"]
            ELSE stage2

(* NetBeat with something to deliver: the clocks it resets (seenAgo,     *)
(* aliveAgo) change on every round and are left out.                       *)
NetNews == NetBeat /\ <<rec, addr, rw, rcv, cut, pubs, guest, met, shown, ep>>'
                       # <<rec, addr, rw, rcv, cut, pubs, guest, met, shown, ep>>

Next ==
  IF ev
  THEN \/ (* Eager (settle runs): a round ends only when no head has a step   *)
          (* left; evaluated before Tick binds the next state.              *)
          /\ \/ ~Eager
             \/ /\ \A h \in Heads : ~ENABLED Busy(h)
                (* the network heartbeat, every second while both run: a  *)
                (* round ends only when it has nothing left to deliver,   *)
                (* lists and acknowledgements as well as records (found   *)
                (* by MC_set8_boot, 2026-12-21: a receiver whose boot     *)
                (* disk came back never got the giver's list, since       *)
                (* the records already agreed).                            *)
                /\ ~ENABLED NetNews
          /\ Tick /\ (MaxTicks = 0 \/ tcount < MaxTicks)
          /\ tcount' = IF MaxTicks = 0 THEN 0 ELSE tcount + 1
          /\ LostNext /\ EndNext(TRUE) /\ DispNext /\ SilNext /\ DoomNext /\ KeptNext(TRUE) /\ UNCHANGED <<ev, calm>> /\ Stage2Next
       \/ Act /\ LostNext /\ EndNext(FALSE) /\ DispNext /\ SilNext /\ DoomNext /\ KeptNext(FALSE) /\ UNCHANGED <<ev, tcount>> /\ Stage2Next
          /\ calm' = IF up' # up \/ hung' # hung \/ net' # net \/ path' # path \/ encl' # encl \/ bootBad' # bootBad
                     THEN tcount ELSE calm
       \/ \E h \in Heads : AgentRestart(h)
          /\ LostNext /\ EndNext(FALSE) /\ DispNext /\ SilNext /\ UNCHANGED <<ev, tcount>> /\ Stage2Next
          /\ calm' = tcount
  ELSE /\ Event /\ ev' = TRUE /\ UNCHANGED <<tcount, stage2, calm>>
       /\ (Scenario = "boot" \/ UNCHANGED bootBad)
       /\ LostNext /\ EndNext(FALSE) /\ DispNext /\ SilNext /\ DoomNext /\ KeptNext(FALSE)

(* Scenario witness, expected to fail (a state showing it): the live fault *)
(* struck during the failover and B serves p1 anyway.                     *)
NoMidSuccess == ~("p1" \in addr["b"] /\ stage2 \in {"idle", "claimed", "imported"})
NotEnd == tcount < MaxTicks
(* Witnesses for 10.5's restart (expected to fail; review 31, AG8): a     *)
(* process restarted over a steady hold that has earned a sign of its own *)
(* and still serves, its addresses up throughout, with both networks cut, *)
(* and with its peer down.                                                 *)
(* Beyond the old countdown (more than L + W rounds since the restart),  *)
(* the fault still present (review 32, AH8: in these runs neither fault   *)
(* can strike twice, so present at the end means present since it struck).*)
NoRestartCut == \A h \in Heads : ~(kept[h] > L + W /\ ~fresh[h] /\ ~hung[h] /\ ~net)
NoRestartAlone == \A h \in Heads : ~(kept[h] > L + W /\ ~fresh[h] /\ ~hung[h] /\ ~up[Peer(h)])

(* Settle runs (Eager): once the round limit is reached, a head serves p1. *)
(* Expected to fail; each schedule it shows is either an availability    *)
(* gap or a pool held back under a stated rule, then excepted by name.    *)
(* Judged only after Settle rounds with no fault or repair (a head going *)
(* down or up, a hang, a network, a path or the shelf changing). The     *)
(* exceptions are stated rules or this model's scope: no head runs an    *)
(* agent; the shelf is off;                                               *)
(* a head reaches no member (ZFS could not run the pool there); a head   *)
(* does not reach every drive of the newest-data list it holds (38: held *)
(* back for a person).                                                    *)
Blocked(h) ==
  \/ ~Agent(h) \/ ~encl
  (* A failed unqueued attempt retires first (review 27, AC4).            *)
  \/ Reached(h, "p1") = {} /\ (tk[h]["p1"] = "idle" \/ "p1" \in imported[h] \cup pend[h])
  \/ ~BootOK(h)                        (* 18.6: it gains nothing *)
     /\ (tk[h]["p1"] = "idle" \/ "p1" \in imported[h] \cup pend[h])
  (* 18.6 (review 17, C4; kept by review 25, AA2): a peer whose boot disk *)
  (* cannot be written cannot record the promise behind its word, so its  *)
  (* pool waits, reported, until the disk works or a person acts.         *)
  (* Every answer is journaled first (15.2), so an own start waits too    *)
  (* (review 26, AB1).                                                     *)
  \/ Agent(Peer(h)) /\ ~BootOK(Peer(h))
     (* Only a step that needs its answer (review 27, AC4): not a move's   *)
     (* take going on without waits, which needs no more. A take by silence    *)
     (* past its first preempt, its peer alive, waits for the deadline or   *)
     (* the answer (found by MC_set5_boot, 2026-12-21: the narrower excuse  *)
     (* failed it).                                                          *)
     /\ ~(tk[h]["p1"] \in {"claimed", "imported"} /\ ~tkWait[h]["p1"])
     (* Not a take by silence its peer's sign should have ended: before  *)
     (* its first displacement it retires, which needs no answer (review *)
     (* 28, AD7).                                                         *)
     /\ ~(tk[h]["p1"] = "claimed" /\ tkWait[h]["p1"] /\ took[h] \cap Mem("p1") = {})
     (* Nor an attempt that must retire or dispose, which needs no answer *)
     (* (review 29, AE14).                                                 *)
     /\ ~(tk[h]["p1"] # "idle" /\ Disp(h, "p1"))
  (* S1 (the user's decision, 2026-12-22): a planned move cut off by both  *)
  (* networks after the giver let go waits, reported, for a network or a   *)
  (* person: the giver, its record naming the receiver, takes nothing     *)
  (* while the receiver runs and has not been read silent; the receiver's  *)
  (* own start is excused below.                                           *)
  \/ /\ ~net /\ Agent(Peer(h))   \* while the receiver runs: else silence decides
     /\ seenAgo[h]["p1"] < H        \* and the giver has not read it silent
     /\ rec[h]["p1"].owner = Peer(h) /\ tk[h]["p1"] = "idle"
     /\ "p1" \notin imported[h] \cup pend[h]
  \/ ~(Req(h, "p1") \subseteq Reached(h, "p1")) /\ "p1" \notin imported[h] \cup pend[h]   \* before the import (I13)
     /\ tk[h]["p1"] = "idle"   \* its attempt retired (review 26, AB7)
  (* 10.8: a take reads more than half the shelf, dead drives counted; a  *)
  (* head reaching no more takes nothing, reported, until a path returns  *)
  (* or a person changes the enclosure list (found by the settle runs,    *)
  (* 2026-12-18: of two drives, one died).                                 *)
  \/ ~MajReach(h) /\ "p1" \notin imported[h] \cup pend[h]   \* before the import (review 23, I13)
     /\ tk[h]["p1"] = "idle"   \* its attempt retired (review 26, AB7)
  (* 11.2 step 7: a take by silence whose copy is open waits for the     *)
  (* address deadline confirmed by a pass, which needs every drive of the  *)
  (* list (10.4, 10.7). A list drive lost after the import leaves it       *)
  (* imported without its address, reported, until the peer answers on a  *)
  (* network or a person acts (found by MC_set5_die, 2026-12-21).          *)
  \/ /\ tk[h]["p1"] = "imported" /\ tkWait[h]["p1"] /\ ~Covers(h, "p1")
     /\ ~(net /\ Agent(Peer(h)))
  (* The model's own bound, not a rule (as MC_progress): h could go on   *)
  (* only by a new generation past MaxGen; a pool h serves under its own *)
  (* entry, or a take already claimed, is not excused (found by the       *)
  (* settle runs, 2026-12-19: a release, a claim and a hand-back used the *)
  (* three generations).                                                   *)
  \/ rec[h]["p1"].n >= MaxGen /\ rec[h]["p1"].owner # h
  (* A take with no contact whose newest list is not one received from    *)
  (* the peer (none received, or its own, newer, since it served the pool  *)
  (* last) has no fast route (RouteA): it needs the slow path (10.8: the   *)
  (* peer read absent on the server heartbeat), which this model leaves to *)
  (* ServerBeat (widened 2026-12-17, when the settle runs first reached    *)
  (* their last round in every branch: B taking over, then restarting     *)
  (* alone).                                                               *)
  \/ /\ ~(net /\ Agent(Peer(h)))
     /\ ~(rcv[h]["p1"].v > 0 /\ rcv[h]["p1"] = rw[h]["p1"])
     /\ "p1" \notin imported[h] \cup pend[h]   \* only while the route is needed (review 22, H13)
  (* With both networks down and the peer running, a head starting its own *)
  (* pool goes by the blocks (10.8, 15.2: the newest broadcast claim names *)
  (* it), also left to ServerBeat: here its start ends on losing contact. *)
  (* Only a head starting its own pool: a take under way is not excused  *)
  (* (review 21, G8).                                                      *)
  \/ /\ ~net /\ Agent(Peer(h)) /\ rec[h]["p1"].owner = h
     /\ tk[h]["p1"] = "idle" /\ "p1" \notin imported[h]
  (* The excuse for reassertion only on the peer's answer is gone: the   *)
  (* blocks' route is modelled (BlockClean; review 28, AD6; review 29,    *)
  (* AE14).                                                               *)
(* Served (review 17, C12): the address over a copy that takes writes,   *)
(* not an address over a suspended copy.                                   *)
Settles == (tcount = MaxTicks /\ tcount - calm >= Settle) =>
             \/ \E h \in Heads : "p1" \in addr[h] /\ Writable(h, "p1")
             \/ \A h \in Heads : Blocked(h)

Spec == Init /\ [][Next]_vars

(* ---- Properties ---- *)
(* No pool can take writes from both heads.                               *)
NoDualWriter == \A p \in Pools : ~(Writable("a", p) /\ Writable("b", p))
(* No pool's address is up on both heads.                                 *)
(* A list a head may use for route (a) is above its cutoff and is one the *)
(* writer still owes a landing on (review 8, O1).                         *)
RcvAboveCut == \A h \in Heads, p \in Pools : rcv[h][p].v > 0 => rcv[h][p].v > cut[h][p]
(* With broadcast, a list below the writer's floor is no longer owed:   *)
(* the holder must read the published one in its majority sweep before   *)
(* it can take (10.8), so it is allowed below every owed version.        *)
RouteOwed == \A h \in Heads, p \in Pools :
  (rcv[h][p].v > 0 /\ p \in WPools(Peer(h)) /\ rcv[h][p].a = Peer(h))
    => \/ rcv[h][p] \in pubs[Peer(h)][p] \cup {rw[Peer(h)][p]}
       \/ Broadcast /\ \A e \in pubs[Peer(h)][p] \cup {rw[Peer(h)][p]} : rcv[h][p].v < e.v
(* Witness, expected to be violated (review 9, P3): a takeover by silence *)
(* reaches an address. A run that cannot violate it excludes ordinary     *)
(* takeovers and says nothing about their safety.                          *)
(* Raise ends the attempt (tk idle), so the witness is the raise enabled. *)
NoSilentServe == \A h \in Heads, p \in Pools : ~(tk[h][p] = "imported" /\ tkWait[h][p] /\ ~up[Peer(h)] /\ RaiseG(h, p))
(* Witness of the address itself (review 10, Q12): a head serves a pool  *)
(* with its address, held by a takeover by silence (bySil), while its    *)
(* peer is down. Expected VIOLATED in the witness configurations.         *)
NoSilentAddr == \A h \in Heads, p \in Pools :
  ~(p \in addr[h] /\ p \in bySil[h] /\ ~up[Peer(h)])
NoDualAddress == \A p \in Pools : ~(p \in addr["a"] /\ p \in addr["b"])

(* ---- Claims of the safety argument ---- *)
(* From docs/reviews/shared-storage-safety-argument.md: each claim as a  *)
(* state predicate, so a broken step fails before two writers or two     *)
(* addresses do. Checked by MC_shared_claims.cfg.                         *)
HolderRegistered == \A d \in Drives : resv[d] = None \/ resv[d] \in regs[d]
(* Amended 2026-12-09: or a member h took its pool without (it lost its  *)
(* path after registering there); h preempts it when it comes back       *)
(* (9.2), and the peer, having let go or been taken over, does not        *)
(* write it meanwhile.                                                    *)
ExtraKeyAccounted ==
  \A h \in Heads, d \in Drives :
    (up[h] /\ resv[d] = Peer(h) /\ h \in regs[d]) =>
      (d \in guest[h] \/ tk[h][PoolOf(d)] \in {"claimed", "own"} \/ d \in miss[h])
GuestExcludesCopy ==
  \A h \in Heads, d \in Drives : d \in guest[h] => PoolOf(d) \notin (imported[h] \cup pend[h])
JobNotAlsoImported == \A h \in Heads : pend[h] \cap imported[h] = {}
EvidenceThisTick ==
  \A h \in Heads : /\ covered[h] # {} => scanned[h]
                   /\ shown[h] => aliveAgo[h] = 0
LocalExpiry ==
  \A h \in Heads :
    /\ addr[h] # {} => aliveAgo[h] <= L + Max(S, W)
    /\ ((imported[h] \ fcopy[h]) \cup pend[h]) # {} => aliveAgo[h] <= L + W
GainNeedsTwoPeriods ==
  \A h \in Heads, p \in Pools :
    (ImportG(h, p) \/ RaiseG(h, p))
      => quiet[h] = 0 /\ wsince[h][p] >= 2
RunnableJobHasNoOtherWriter ==
  \A h \in Heads, p \in Pools : ImportDoneG(h, p) => ~Writable(Peer(h), p)
AddressCanRiseAlone ==
  \A h \in Heads, p \in Pools : RaiseG(h, p) => p \notin addr[Peer(h)]
(* A planned move's no-wait take not yet spent (by the history, not by   *)
(* the take's own mark) still covers every step of the take, to the       *)
(* address (S1; before 2026-12-22, a release's).                          *)
MoveStillCoversFence ==
  \A h \in Heads, p \in Pools :
    (tk[h][p] \in {"claimed", "imported"} /\ ~tkWait[h][p] /\ p \notin lost[h]
     /\ (RaiseG(h, p) \/ \E d \in Mem(p) : RegG(h, p, d) \/ PreG(h, p, d)))
      => p \notin addr[Peer(h)]
(* Review 33, AI5: a no-wait take that has not observed a loss gains     *)
(* nothing (no register, preempt, import or address) while the peer has a *)
(* copy, a queued job or the address, whatever the drives did meanwhile.  *)
MoveCoversCopies ==
  \A h \in Heads, p \in Pools :
    (tk[h][p] \in {"claimed", "imported"} /\ ~tkWait[h][p]
     /\ (RaiseG(h, p) \/ ImportG(h, p) \/ \E d \in Mem(p) : RegG(h, p, d) \/ PreG(h, p, d)))
      => p \notin addr[Peer(h)] \cup imported[Peer(h)] \cup pend[Peer(h)]
(* Witness (review 33, AI6), expected to fail: the giver lets go of p1 on  *)
(* the receiver's claim read from its blocks (with NoNetMerge, no network *)
(* merge carries it).                                                      *)
NoBlockLetGo == ~(rec["a"]["p1"].owner = "b" /\ "p1" \notin imported["a"] \cup pend["a"] \cup addr["a"]
                  /\ tk["a"]["p1"] = "idle")
(* Holding every member again after losing one never restores the        *)
(* no-wait take (review 6, X1).                                           *)
ReheldMoveSpent ==
  \A h \in Heads, p \in Pools :
    (tk[h][p] \in {"claimed", "imported"} /\ p \in lost[h] /\ \A d \in Mem(p) : resv[d] = h) => tkWait[h][p]   \* not an own start (review 29, AE6)
OneMeaningPerVersion ==
  \A p \in Pools :
    LET es == {rec[h][p] : h \in Heads} \cup {blk[h][p] : h \in Heads}
    IN \A e, f \in es : (e.n = f.n /\ e.by = f.by) => e = f
FirstPreemptStillSilent ==
  \A h \in Heads, p \in Pools :
    (tk[h][p] = "claimed" /\ tkWait[h][p] /\ took[h] \cap Mem(p) = {}
     /\ \E d \in Mem(p) : PreG(h, p, d)) => (seenAgo[h][p] >= H /\ Fresh(h, p))
SilentClaimExcludesImmediateGain ==
  \A r \in Heads, p \in Pools :
    LET q == Peer(r) IN
    (ClaimSilentG(r, p) /\ seenAgo[r][p] >= Aw /\ quiet[q] = 0)
      => ~(ImportG(q, p) \/ RaiseG(q, p))

=============================================================================
