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
(* seenAgo[h] counts how long h has seen no sign of its peer; it advances *)
(* only while h reads at least half of the drives its peer holds (10.4,   *)
(* Half; 2026-12-09).                                                     *)
(* A step that rests on silence (a claim, the drive wait, raising the     *)
(* address) is taken only on a pass made in the same tick (Fresh, 10.4): *)
(* up to a tick old, it may miss a write made after it. aliveAgo[h]       *)
(* counts how long since h                                                *)
(* last showed it was alive: its disk heartbeat landed on more than half  *)
(* of the drives it holds, or the peer answered a network heartbeat       *)
(* (10.5).                                                                 *)
(*                                                                         *)
(* Time is discrete and relative (counters that Tick moves, capped).     *)
(* Clocks are exact; rate error is argued in the protocol.               *)
(* Each tick, every running agent holding drives writes its round, and    *)
(* every running agent makes a pass, before time passes (a slow agent is  *)
(* a hang, a fault; a hang makes a take of a released pool wait as a      *)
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
(* pool's drives (11.6). A starting agent takes no released pool before  *)
(* it has heard its peer (15.2).                                           *)
(*                                                                         *)
(* Records: each head's record holds, per pool, the owner and a           *)
(* generation <<n, by>> (n first, then the claiming head), so entries     *)
(* from two heads never tie (18.2). Every change of owner is a new        *)
(* generation: a claim, a release, a take of a released pool, and a       *)
(* holder's claim after a merge named the peer (18.3). A head that        *)
(* released a pool does not take it by silence until it has seen the     *)
(* peer hold every member (gave, 13.5). A disk heartbeat                  *)
(* carries the writer's record as of that write (blk), read by the peer   *)
(* at its next read of a changed slot.                                     *)
(*                                                                         *)
(* Handover through the drives (13.2): with the networks down, the head   *)
(* that serves a pool may invite its peer to report on one drive; the     *)
(* peer registers a guest key there (Answer), writes its slot, and the    *)
(* key is removed by either head (GuestOut, EndGuest). The guest answers *)
(* only with no copy and no job of that pool. Releases themselves happen  *)
(* at any moment, which covers every trigger.                              *)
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
(*   PeerFirst:        a release reaches the peer before the giver has    *)
(*                     dropped the address (12.1);                         *)
(*   GuestAny:         a head answers an invitation while it has a copy   *)
(*                     or a job of that pool (13.2);                       *)
(*   ClearLoose:       a suspended pool is resumed without this head      *)
(*                     being the only registrant on every member (14.3);  *)
(*   KeepStrayKeys:    a key registered by a takeover that never finished *)
(*                     stays on the drives (8.8);                          *)
(*   TakeBack:         a head takes back by silence a pool it released     *)
(*                     before seeing the peer hold it (13.5);              *)
(*   OwnPreempts:      serving its own pool after a merge, a head preempts *)
(*                     the peer's key on the record's word (9.5);          *)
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
  PeerFirst,
  \* @type: Bool;
  GuestAny,
  \* @type: Bool;
  ClearLoose,
  \* @type: Bool;
  KeepStrayKeys,
  \* @type: Bool;
  TakeBack,
  \* @type: Bool;
  OwnPreempts,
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
  FaultKinds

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
AliveCap == L + Max(S, W) + 1
Maj(X, Y) == 2 * Cardinality(X) > Cardinality(Y)   \* X is more than half of Y
(* A reader of at least half of the peer's drives meets every set of more *)
(* than half that keeps the peer alive (10.4; 2026-12-09).               *)
Half(X, Y) == 2 * Cardinality(X) >= Cardinality(Y)

(* Apalache's name for a record entry's type (2026-12-09).                *)
\* @typeAlias: entry = {n: Int, by: Str, owner: Str, rel: Bool};
SharedDiskAliases == TRUE
Entry == [n : 0..MaxGen, by : Heads, owner : Heads, rel : BOOLEAN]
\* @type: ($entry, $entry) => Bool;
Newer(e, f) == e.n > f.n \/ (e.n = f.n /\ Rank(e.by) > Rank(f.by))
\* @type: (Str -> $entry, Str -> $entry) => (Str -> $entry);
MergeRec(r, s) == [p \in Pools |-> IF Newer(s[p], r[p]) THEN s[p] ELSE r[p]]
InitRec == [p \in Pools |-> [n |-> 0, by |-> InitOwner(p), owner |-> InitOwner(p), rel |-> FALSE]]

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
  \* [Heads -> [Pools -> {"idle", "claimed", "own", "imported", "ownImported"}]]
  \* "own": serving its own pool after a merge; never preempts the peer
  \* @type: Str -> (Str -> Str);
  tk,
  \* [Heads -> [Pools -> BOOLEAN]]: the address must wait (11.3)
  \* @type: Str -> (Str -> Bool);
  tkWait,
  \* [Heads -> BOOLEAN]: has merged with its peer since it started
  \* @type: Str -> Bool;
  met,
  \* @type: Str -> Int;
  seenAgo,
  \* @type: Str -> Int;
  aliveAgo,
  \* [Heads -> [Drives -> BOOLEAN]]: the peer's slot changed since h last read it
  \* @type: Str -> (Str -> Bool);
  unseen,
  \* [Heads -> SUBSET Drives]: h's guest key, answering an invitation (13.2)
  \* @type: Str -> Set(Str);
  guest,
  \* [Heads -> SUBSET Pools]: PeerFirst only: released, address not yet dropped
  \* @type: Str -> Set(Str);
  relPend,
  \* [Heads -> SUBSET Pools]: a copy TrueNAS imported by itself, still there
  \* @type: Str -> Set(Str);
  fcopy,
  \* [Heads -> SUBSET Pools]: released by h, not yet seen held by the peer (13.5)
  \* @type: Str -> Set(Str);
  gave,
  \* [Heads -> BOOLEAN]: h has written its round this tick
  \* @type: Str -> Bool;
  beat,
  \* [Heads -> BOOLEAN]: h has made a pass this tick
  \* @type: Str -> Bool;
  scanned,
  \* [Heads -> BOOLEAN]: h was visible this tick (a network exchange, or a disk round on more than half its drives)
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
  \* [Heads -> BOOLEAN]: h's latest pass this tick read more than half of the drives its peer holds
  \* @type: Str -> Bool;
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
  \* SUBSET Drives: drives dropped from the heartbeat sets by both heads' agreement, reached by neither (10.7)
  \* @type: Set(Str);
  gone

vars == <<up, hung, net, encl, path, regs, resv, imported, pend, susp, addr, rec, blk,
          tk, tkWait, met, seenAgo, aliveAgo, unseen, guest, relPend, fcopy, gave, beat, scanned, quiet, shown, moved, covered, based, took, rb, lost, ended, miss, faults, rset, bbase, expd, gone>>

\* @type: (Str, Str, Str -> Bool, Str -> Set(Str), Bool, Str -> Set(Str), Str -> Str) => Bool;
CW(h, d, up_, path_, encl_, regs_, resv_) ==
  up_[h] /\ d \in path_[h] /\ encl_ /\ (resv_[d] = None \/ h \in regs_[d])
CanWrite(h, d) == CW(h, d, up, path, encl, regs, resv)
Writable(h, p) == p \in imported[h] /\ p \notin susp[h] /\ \E d \in Mem(p) : CanWrite(h, d)
Agent(h) == up[h] /\ ~hung[h]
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
(* The address (Raise, Resume) rests on the members this import was made  *)
(* from: one it was made without that has come back still carrying the   *)
(* peer's old key takes none of h's writes and waits for ReclaimMissing; *)
(* it does not hold the address back (9.2, 11.2; review of 2026-12-09,   *)
(* G3).                                                                   *)
Awaiting(h, p) == {d \in Mem(p) \cap miss[h] : resv[d] = Peer(h)}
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
Alive(h) == aliveAgo[h] < L
(* Serving its own pool without a takeover: in contact, and the peer's   *)
(* fresh report says it does not hold the pool; checked at every step.   *)
OwnOK(h, p) == StaleOwn \/ (net /\ Agent(Peer(h)) /\ p \notin imported[Peer(h)]
                                 /\ p \notin pend[Peer(h)])

(* Disk heartbeats (10.2 to 10.5, 10.7). h writes its slot on the set     *)
(* drives it holds of the pools it has a copy of, a job queued for, or is  *)
(* taking; it keeps h alive if it lands on enough of each such pool.       *)
Held(h) == {d \in Drives : resv[d] = h}
(* Heartbeat sets are per pool (10.7, the user's decision of 2026-12-11): *)
(* a pool of five drives or fewer uses all of them, so in the model every *)
(* member, less the drives both heads agreed to drop, which neither       *)
(* reaches (gone; 10.7, set changes). p1 is a mirror of its members (it   *)
(* can lose all but one), p2 a single drive (it can lose none). The set's *)
(* tolerance counts a dropped member as lost already, and is at most one  *)
(* less than the set's size (a mirror wider than its set; 10.7).          *)
Tol(p) == IF p = "p1" THEN Cardinality(P1) - 1 ELSE 0
SetOf(p) == Mem(p) \ gone
TolS(p) == Min(Max(Tol(p) - Cardinality(Mem(p) \cap gone), 0),
               Max(Cardinality(SetOf(p)) - 1, 0))
SetDrives == UNION {SetOf(p) : p \in Pools}
(* The reader's view: the peer's pools are those where it holds a set     *)
(* drive (10.3, 10.7).                                                     *)
HeldPools(h) == {p \in Pools : \E d \in SetOf(p) : resv[d] = h}
(* The writer's pools: where it holds a set drive and has a copy, a job   *)
(* or a takeover under way. A reservation left on a drive of a pool it no *)
(* longer has is not one (review of 2026-12-11, J4).                       *)
WPools(h) == {p \in HeldPools(h) : p \in imported[h] \cup pend[h] \/ tk[h][p] # "idle"}
WDrives(h) == {d \in Held(h) \cap SetDrives : PoolOf(d) \in WPools(h)}
Landed(h) == {d \in WDrives(h) : CanWrite(h, d)}
(* Alive on p: its round landed on more of p's set than p could still    *)
(* lose, counting the set drives h does not hold as lost already, and on  *)
(* one at least (10.7; review of 2026-12-11, J5).                         *)
AliveOn(h, p) == LET Hd == SetOf(p) \cap Held(h) IN
  Cardinality(Hd \cap Landed(h)) >= Max(TolS(p) - Cardinality(SetOf(p) \ Hd) + 1, 1)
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
BlkR(r, d) == ReachD(r, d) /\ (d \in PeerSet(r) \/ d \in rset[r])
(* r's silence count may advance: for one of its peer's pools, it read   *)
(* as many of the pool's set as ZFS needs to import it, or the peer holds *)
(* none and r reaches the enclosure. With the writer alive on every pool  *)
(* it writes for, the two share a drive of that pool (10.7).              *)
(* Only a drive whose slot r has read before since its start counts: a   *)
(* first read sets the baseline and shows no change (10.3; argument W1). *)
ReadsPeer(r) ==
  LET q == Peer(r)
      B == {d \in path[r] : bbase[r][d]} IN
  encl /\ IF HeldPools(q) = {} THEN path[r] # {}
          ELSE IF AnyDrive THEN B \cap Held(q) \cap SetDrives # {}
          (* for one of the peer's pools, as many of its set, read as the  *)
          (* peer's, as ZFS needs to import it (10.4, 10.7)                 *)
          ELSE \E p \in HeldPools(q) :
                 Cardinality({d \in SetOf(p) \cap B : resv[d] = q})
                   >= Cardinality(SetOf(p)) - TolS(p)
(* r has read every changed slot and holder on the drives it reaches.     *)
ScanDone(r) == \A d \in Drives : ReachD(r, d) =>
                 /\ BlkR(r, d) => (~unseen[r][d] /\ bbase[r][d])
                 /\ ~moved[r][d] /\ based[r][d]
(* A sign of life: a changed slot or a new holder on a drive read before  *)
(* (argument W1); or a slot read at the last pass that has left the       *)
(* peer's sets and can no longer be read: a lost read never shows that    *)
(* nothing landed (review of 2026-12-11, J1).                              *)
Sign(r) ==
  \/ \E d \in Drives : ReachD(r, d) /\ ((BlkR(r, d) /\ bbase[r][d] /\ unseen[r][d])
                                       \/ (based[r][d] /\ moved[r][d]))
  \/ \E d \in rset[r] : d \notin PeerSet(r) /\ ~ReachD(r, d)
(* r reads a block the peer wrote since r's last read: only that brings   *)
(* a record; a new holder alone is a sign but brings none (review 4, U3). *)
BlockRead(r) == \E d \in Drives : BlkR(r, d) /\ unseen[r][d]
(* A step resting on silence needs a pass in this tick (10.4): it may be  *)
(* up to a tick old, and miss a write made after it.                      *)
(* The pass must itself have covered more than half of the drives the     *)
(* peer holds: silence counted over other drives is not spent (review 5, *)
(* V1).                                                                   *)
Fresh(r) == CountFailedReads \/ StaleSilence \/ (scanned[r] /\ covered[r])
(* The old head's deadline has run out since it was last seen: on a fresh *)
(* pass now, or on one earlier in this takeover (expd). Once its copy has *)
(* expired the takeover no longer needs to read it silent: after its own  *)
(* preempt it may have no drive of the old head's left to read, as when  *)
(* the old head still holds a dead member (11.2; review of 2026-12-11,   *)
(* J2). A later sign can only come from the old head started again.      *)
Expired(h, p) == (seenAgo[h] >= Aw /\ Fresh(h)) \/ p \in expd[h]

(* h was visible this tick: a heartbeat exchange on the networks with a  *)
(* running peer, or a disk round that landed on more than half the drives *)
(* it holds, the drives a peer acting on silence must read (review 4, U1, *)
(* U2); a guest answer does not count. A head not visible in a tick (stalled, starting, cut off from *)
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
  /\ tk \in [Heads -> [Pools -> {"idle", "claimed", "own", "imported", "ownImported"}]]
  /\ seenAgo \in [Heads -> 0..SeenCap] /\ aliveAgo \in [Heads -> 0..AliveCap]
  /\ unseen \in [Heads -> [Drives -> BOOLEAN]]
  /\ guest \in [Heads -> SUBSET Drives] /\ gave \in [Heads -> SUBSET Pools]
  /\ beat \in [Heads -> BOOLEAN] /\ scanned \in [Heads -> BOOLEAN]
  /\ quiet \in [Heads -> 0..2] /\ shown \in [Heads -> BOOLEAN]
  /\ moved \in [Heads -> [Drives -> BOOLEAN]] /\ covered \in [Heads -> BOOLEAN]
  /\ based \in [Heads -> [Drives -> BOOLEAN]] /\ took \in [Heads -> SUBSET Drives]
  /\ rb \in [Heads -> SUBSET Drives] /\ miss \in [Heads -> SUBSET Drives] /\ lost \in [Heads -> SUBSET Pools] /\ ended \in [Heads -> SUBSET Pools]
  /\ rset \in [Heads -> SUBSET Drives] /\ bbase \in [Heads -> [Drives -> BOOLEAN]]
  /\ expd \in [Heads -> SUBSET Pools] /\ gone \in SUBSET Drives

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
  /\ seenAgo = [h \in Heads |-> 0] /\ aliveAgo = [h \in Heads |-> 0]
  /\ unseen = [h \in Heads |-> [d \in Drives |-> FALSE]]
  /\ guest = [h \in Heads |-> {}]
  /\ relPend = [h \in Heads |-> {}]
  /\ fcopy = [h \in Heads |-> {}]
  /\ gave = [h \in Heads |-> {}]
  /\ beat = [h \in Heads |-> FALSE] /\ scanned = [h \in Heads |-> FALSE]
  /\ quiet = [h \in Heads |-> 0] /\ shown = [h \in Heads |-> FALSE]
  /\ moved = [h \in Heads |-> [d \in Drives |-> FALSE]] /\ covered = [h \in Heads |-> FALSE]
  /\ based = [h \in Heads |-> [d \in Drives |-> d \notin StartDead]] /\ took = [h \in Heads |-> {}]
  /\ bbase = [h \in Heads |-> [d \in Drives |-> d \notin StartDead]]
  /\ rset = [h \in Heads |-> {}] /\ expd = [h \in Heads |-> {}] /\ gone = StartDead
  /\ rb = [h \in Heads |-> {}] /\ lost = [h \in Heads |-> {}] /\ ended = [h \in Heads |-> {}]
  /\ faults = 0
  /\ miss = [h \in Heads |-> {}]

(* ---- Time ---- *)
(* A tick whose passes did not cover the peer's drives restarts the count *)
(* rather than freezing it (review 5, V1); a stopped agent's stays.        *)
Reads(h) == Agent(h) /\ (CountFailedReads \/ covered[h])
(* Heartbeats run every period: before time passes, each running agent   *)
(* has written its round where it counts and read every drive it reaches. *)
BeatsDone ==
  /\ (net /\ \A h \in Heads : Agent(h)) => \A h \in Heads : seenAgo[h] = 0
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
       /\ (up[h] /\ addr[h] # {}) => aliveAgo[h] + 1 <= L + (IF hung[h] THEN W ELSE S)
       /\ (up[h] /\ Holding(h)) => aliveAgo[h] + 1 <= L + W
  /\ seenAgo' = [h \in Heads |-> IF Reads(h) THEN Min(seenAgo[h] + 1, SeenCap)
                                  ELSE IF Agent(h) THEN 0 ELSE seenAgo[h]]
  /\ aliveAgo' = [h \in Heads |-> Min(aliveAgo[h] + 1, AliveCap)]
  /\ beat' = [h \in Heads |-> FALSE] /\ scanned' = [h \in Heads |-> FALSE]
  /\ shown' = [h \in Heads |-> FALSE] /\ covered' = [h \in Heads |-> FALSE]
  /\ quiet' = [h \in Heads |-> IF ~Visible(h) THEN 2 ELSE IF quiet[h] > 0 THEN quiet[h] - 1 ELSE 0]
  /\ rb' = [h \in Heads |-> {}]          \* a read-back serves only the period it was made in (8.4)
  /\ UNCHANGED <<up, hung, net, path, encl, regs, resv, imported, pend, susp, addr,
                 rec, blk, tk, tkWait, met, unseen, guest, relPend, fcopy, faults, gave, moved, based, took, miss, rset, bbase, expd, gone>>

(* ---- Heartbeats ---- *)
(* Both networks: both agents running and the link up. Records merge. A  *)
(* head whose merged record gives a pool to the peer stops serving it,    *)
(* unless it holds every member: then the drives say it owns the pool,    *)
(* and it keeps serving (18.3; Reclaim sets the record right).            *)
NetBeat ==
  /\ net /\ \A h \in Heads : Agent(h)
  /\ LET m == MergeRec(rec["a"], rec["b"]) IN
     /\ rec' = [h \in Heads |-> m]
     /\ addr' = [h \in Heads |-> {p \in addr[h] : m[p].owner = h \/ p \in relPend[h]
                                      \/ \A d \in Mem(p) : resv[d] = h}]
  (* 13.5 (review of 2026-12-09, G4): the peer's report that it serves a  *)
  (* pool this head released (imported, address up) ends the release's   *)
  (* finality, as its holding every member does: its take is complete,   *)
  (* though a member it could not reach still carries this head's key.   *)
  /\ gave' = [h \in Heads |-> gave[h] \ addr[Peer(h)]]
  (* 10.7, set changes: in contact, the two agree to drop from the sets   *)
  (* the drives neither reaches, and to take back those they reach again. *)
  (* The model makes the change at once; SetChange.tla checks the steps   *)
  (* that make it safe while rounds and passes go on.                      *)
  /\ gone' = {d \in Drives : \A h \in Heads : ~ReachD(h, d)}
  /\ seenAgo' = [h \in Heads |-> 0] /\ aliveAgo' = [h \in Heads |-> 0]
  /\ met' = [h \in Heads |-> TRUE] /\ shown' = [h \in Heads |-> TRUE]
  /\ UNCHANGED <<up, hung, net, path, encl, regs, resv, imported, pend, susp, blk, tk,
                 tkWait, relPend, fcopy, faults, unseen, guest, beat, scanned, quiet, moved, covered, based, took, rb, miss, rset, bbase, expd>>

(* h writes its slot on the set drives of the pools it writes for (10.7); *)
(* it lands where h can write, and counts for h's liveness only if alive *)
(* on each of those pools. The slot carries h's record as of now.        *)
DiskBeat(h) ==
  /\ Agent(h) /\ Landed(h) # {}
  /\ aliveAgo' = IF Credit(h) THEN [aliveAgo EXCEPT ![h] = 0] ELSE aliveAgo
  /\ unseen' = [unseen EXCEPT ![Peer(h)] = [d \in Drives |-> @[d] \/ d \in Landed(h)]]
  /\ beat' = [beat EXCEPT ![h] = TRUE]
  /\ shown' = IF Credit(h) THEN [shown EXCEPT ![h] = TRUE] ELSE shown
  /\ blk' = [blk EXCEPT ![h] = [p \in Pools |->
                  IF rec[h][p].owner = h \/ rec[h][p].rel THEN rec[h][p] ELSE InitRec[p]]]
  /\ UNCHANGED <<up, hung, net, path, encl, regs, resv, imported, pend, susp, addr,
                 rec, tk, tkWait, met, seenAgo, guest, relPend, fcopy, faults, gave, scanned, quiet, moved, covered, based, took, rb, miss, rset, bbase, expd, gone>>

(* r reads the peer's slot on every drive it reaches. A changed slot is   *)
(* a sign of life now, and brings the peer's entries for pools it owns or *)
(* released; a pass that reads no changed slot brings no record (review  *)
(* 3, T2).                                                               *)
Scan(r) ==
  /\ Agent(r) /\ (~scanned[r] \/ ~ScanDone(r))
  /\ scanned' = [scanned EXCEPT ![r] = TRUE]
  /\ covered' = [covered EXCEPT ![r] = ReadsPeer(r)]
  /\ based' = [based EXCEPT ![r] = [d \in Drives |-> @[d] \/ ReachD(r, d)]]
  /\ bbase' = [bbase EXCEPT ![r] = [d \in Drives |-> @[d] \/ BlkR(r, d)]]
  /\ rset' = [rset EXCEPT ![r] = {d \in PeerSet(r) : ReachD(r, d)}]
  (* The old head's deadline has run out on this fresh pass: the latch   *)
  (* holds for the rest of the takeover (11.2; J2).                       *)
  /\ expd' = [expd EXCEPT ![r] = @ \cup
                {p \in Pools : tk[r][p] \in {"claimed", "imported"} /\ ~Sign(r)
                               /\ seenAgo[r] >= Aw /\ ReadsPeer(r)}]
  (* 13.5: the same pass shows whether the peer holds every member of a  *)
  (* pool r released: from then on the pool is the peer's like any other. *)
  /\ gave' = [gave EXCEPT ![r] = {p \in @ : ~\A d \in Mem(p) :
                                     resv[d] = Peer(r) /\ ReachD(r, d)}]
  /\ LET q == Peer(r) IN
     /\ seenAgo' = IF Sign(r) THEN [seenAgo EXCEPT ![r] = 0] ELSE seenAgo
     /\ unseen' = [unseen EXCEPT ![r] = [d \in Drives |-> @[d] /\ ~BlkR(r, d)]]
     /\ moved' = [moved EXCEPT ![r] = [d \in Drives |-> @[d] /\ ~ReachD(r, d)]]
     /\ rec' = IF ~BlockRead(r) THEN rec ELSE [rec EXCEPT ![r] =
          [p \in Pools |-> IF (blk[q][p].owner = q \/ blk[q][p].rel)
                              /\ Newer(blk[q][p], rec[r][p])
                           THEN blk[q][p] ELSE rec[r][p]]]
  /\ UNCHANGED <<up, hung, net, path, encl, regs, resv, imported, pend, susp, addr,
                 blk, tk, tkWait, met, aliveAgo, guest, relPend, fcopy, faults, beat, quiet, shown, took, rb, miss, gone>>

(* ---- A serving head's duties ---- *)
(* 10.5: not alive for L, drop every address. Letting go is never gated.  *)
StopNotAlive(h) ==
  /\ ~NoLiveness /\ Agent(h) /\ ~Alive(h) /\ addr[h] # {}
  /\ addr' = [addr EXCEPT ![h] = {}]
  /\ UNCHANGED <<up, hung, net, path, encl, regs, resv, imported, pend, susp, rec, blk,
                 tk, tkWait, met, seenAgo, aliveAgo, unseen, guest, relPend, fcopy, faults, gave, beat, scanned, quiet, shown, moved, covered, based, took, rb, miss, rset, bbase, expd, gone>>

(* 9.3: its key gone from a member it reads, it stops serving the pool.   *)
KeyGone(h, p) ==
  /\ ~KeepServing /\ Agent(h) /\ p \in addr[h]
  /\ \E d \in Mem(p) : ReachD(h, d) /\ (resv[d] # h \/ h \notin regs[d])
                        /\ ~(d \in miss[h] /\ resv[d] = Peer(h))
  /\ addr' = [addr EXCEPT ![h] = @ \ {p}]
  /\ UNCHANGED <<up, hung, net, path, encl, regs, resv, imported, pend, susp, rec, blk,
                 tk, tkWait, met, seenAgo, aliveAgo, unseen, guest, relPend, fcopy, faults, gave, beat, scanned, quiet, shown, moved, covered, based, took, rb, miss, rset, bbase, expd, gone>>

(* A pool it does not serve is exported, unless suspended. A copy that    *)
(* TrueNAS imported by itself goes with it.                               *)
(* 8.8 (2026-12-11): it removes its key from each member it does not hold *)
(* (one the pool was imported without, still the peer's); a member it    *)
(* cannot reach stays marked, its key removed once reached (DropKey).     *)
(* Found by MC_shared_claims: exporting forgot the key, and it stayed.   *)
Stray(h, p) == {d \in Mem(p) : h \in regs[d] /\ resv[d] # h /\ d \notin guest[h]}
Export(h, p) ==
  /\ Agent(h) /\ p \in imported[h] /\ p \notin addr[h] /\ p \notin susp[h]
  /\ tk[h][p] = "idle"
  /\ \E d \in Mem(p) : CanWrite(h, d)
  /\ imported' = [imported EXCEPT ![h] = @ \ {p}]
  /\ fcopy' = [fcopy EXCEPT ![h] = @ \ {p}]
  /\ regs' = IF KeepStrayKeys THEN regs
             ELSE [d \in Drives |-> IF d \in Stray(h, p) /\ ReachD(h, d)
                                    THEN regs[d] \ {h} ELSE regs[d]]
  /\ miss' = [miss EXCEPT ![h] = (@ \ Mem(p))
                 \cup (IF KeepStrayKeys THEN {} ELSE {d \in Stray(h, p) : ~ReachD(h, d)})]
  /\ UNCHANGED <<up, hung, net, path, encl, resv, pend, susp, addr, rec, blk, tk,
                 tkWait, met, seenAgo, aliveAgo, unseen, guest, relPend, faults, gave, beat, scanned, quiet, shown, moved, covered, based, took, rb, rset, bbase, expd, gone>>
(* 8.8: a key left on a member of a pool this head no longer has, out of  *)
(* reach when it exported, is removed once the member is reached.         *)
DropKey(h, d) ==
  /\ ~KeepStrayKeys /\ Agent(h) /\ ReachD(h, d) /\ d \in miss[h]
  /\ PoolOf(d) \notin imported[h] \cup pend[h]
  /\ regs' = [regs EXCEPT ![d] = IF resv[d] # h THEN @ \ {h} ELSE @]
  /\ miss' = [miss EXCEPT ![h] = @ \ {d}]
  /\ UNCHANGED <<up, hung, net, path, encl, resv, imported, pend, susp, addr, rec, blk, tk,
                 tkWait, met, seenAgo, aliveAgo, unseen, guest, relPend, fcopy, faults, gave, beat, scanned, quiet, shown, moved, covered, based, took, rb, rset, bbase, expd, gone>>

(* 9.2 / 14.3: the owner by its record re-reserves an unreserved member,  *)
(* on the peer's fresh report that it does not hold the pool (15.2).      *)
ReReg(h, p, d) ==
  /\ Agent(h) /\ ReachD(h, d) /\ d \in Mem(p) /\ rec[h][p].owner = h /\ OwnOK(h, p)
  /\ p \in imported[h] /\ resv[d] = None /\ h \notin regs[d]
  /\ regs' = [regs EXCEPT ![d] = @ \cup {h}] /\ rb' = [rb EXCEPT ![h] = @ \ Cmd(p, d)]
  /\ UNCHANGED <<up, hung, net, path, encl, resv, imported, pend, susp, addr, rec, blk,
                 tk, tkWait, met, seenAgo, aliveAgo, unseen, guest, relPend, fcopy, faults, gave, beat, scanned, quiet, shown, moved, covered, based, took, miss, rset, bbase, expd, gone>>
ReTake(h, p, d) ==
  /\ Agent(h) /\ ReachD(h, d) /\ d \in Mem(p) /\ rec[h][p].owner = h /\ OwnOK(h, p)
  /\ p \in imported[h] /\ resv[d] = None /\ h \in regs[d]
  /\ regs' = [regs EXCEPT ![d] = {h}] /\ resv' = [resv EXCEPT ![d] = h]
  /\ moved' = IF resv[d] # h THEN [moved EXCEPT ![Peer(h)][d] = TRUE] ELSE moved   \* a new holder is a sign of life (10.3)
  /\ guest' = [g \in Heads |-> guest[g] \ {d}]
  /\ tkWait' = IF Spent(h, d) THEN [tkWait EXCEPT ![h][p] = TRUE] ELSE tkWait
  /\ rb' = [rb EXCEPT ![h] = @ \ Cmd(p, d)]
  /\ UNCHANGED <<susp, up, hung, net, path, encl, imported, pend, addr, rec, blk, tk,
                 met, seenAgo, aliveAgo, relPend, fcopy, faults, gave, beat, scanned, quiet, shown, unseen, covered, based, took, miss, rset, bbase, expd, gone>>

(* 8.4: h reads one member's reservation back: its own alone, or not.   *)
(* Read while a takeover is under way or the pool is imported. A member *)
(* taken in this takeover and found held by another spends a release     *)
(* (13.3).                                                                *)
ReadBack(h, d) ==
  /\ Agent(h) /\ ReachD(h, d)
  /\ tk[h][PoolOf(d)] # "idle" \/ PoolOf(d) \in imported[h]
  /\ LET ok == resv[d] = h /\ regs[d] = {h} IN
     /\ rb' = [rb EXCEPT ![h] = IF ok THEN @ \cup {d} ELSE @ \ {d}]
     /\ tkWait' = IF Spent(h, d) /\ tk[h][PoolOf(d)] \in {"claimed", "imported"}
                  THEN [tkWait EXCEPT ![h][PoolOf(d)] = TRUE] ELSE tkWait
  /\ <<rb', tkWait'>> # <<rb, tkWait>>
  /\ UNCHANGED <<up, hung, net, path, encl, regs, resv, imported, pend, susp, addr, rec, blk,
                 tk, met, seenAgo, aliveAgo, unseen, guest, relPend, fcopy, faults, gave, beat, scanned, quiet, shown, moved, covered, based, took, miss, rset, bbase, expd, gone>>

(* ZFS suspends a pool when it next writes and no member takes the write; *)
(* an idle pool may not write for a long while, so this may never happen. *)
Suspend(h, p) ==
  /\ up[h] /\ p \in imported[h] /\ p \notin susp[h]
  /\ \A d \in Mem(p) : ~CanWrite(h, d)
  /\ susp' = [susp EXCEPT ![h] = @ \cup {p}]
  /\ UNCHANGED <<up, hung, net, path, encl, regs, resv, imported, pend, addr, rec, blk,
                 tk, tkWait, met, seenAgo, aliveAgo, unseen, guest, relPend, fcopy, faults, gave, beat, scanned, quiet, shown, moved, covered, based, took, rb, miss, rset, bbase, expd, gone>>

(* 14.3: resume a suspended pool once this head alone holds every member, *)
(* read back, as the address does (ReadServe): a member the import was    *)
(* made without that has come back still carrying the peer's old key does *)
(* not hold the pool down (review of 2026-12-11, H1).                     *)
ClearG(h, p) ==
  /\ Settled(h)
  /\ Agent(h) /\ p \in susp[h] /\ rec[h][p].owner = h
  /\ ClearLoose \/ ReadServe(h, p)
  /\ \E d \in Mem(p) : CanWrite(h, d)
Clear(h, p) ==
  /\ ClearG(h, p)
  /\ susp' = [susp EXCEPT ![h] = @ \ {p}] /\ rb' = [rb EXCEPT ![h] = @ \ Mem(p)]
  /\ UNCHANGED <<up, hung, net, path, encl, regs, resv, imported, pend, addr, rec, blk,
                 tk, tkWait, met, seenAgo, aliveAgo, unseen, guest, relPend, fcopy, faults, gave, beat, scanned, quiet, shown, moved, covered, based, took, miss, rset, bbase, expd, gone>>

(* Raise the address again on a pool it still holds alone and owns.       *)
ResumeG(h, p) ==
  /\ Settled(h)
  /\ Agent(h) /\ Alive(h) /\ met[h]
  /\ p \in imported[h] /\ p \notin susp[h] /\ p \notin addr[h]
  /\ rec[h][p].owner = h /\ ~rec[h][p].rel /\ tk[h][p] = "idle"
  /\ ReadServe(h, p)
Resume(h, p) ==
  /\ ResumeG(h, p)
  /\ addr' = [addr EXCEPT ![h] = @ \cup {p}] /\ rb' = [rb EXCEPT ![h] = @ \ Mem(p)]
  /\ UNCHANGED <<up, hung, net, path, encl, regs, resv, imported, pend, susp, rec, blk,
                 tk, tkWait, met, seenAgo, aliveAgo, unseen, guest, relPend, fcopy, faults, gave, beat, scanned, quiet, shown, moved, covered, based, took, miss, rset, bbase, expd, gone>>

(* 18.3: a merge named the peer, but this head holds every member and     *)
(* serves the pool: it claims the next generation, so the record follows  *)
(* the drives.                                                            *)
Reclaim(h, p) ==
  /\ Agent(h) /\ p \in addr[h] /\ rec[h][p].owner # h /\ rec[h][p].n < MaxGen
  /\ \A d \in Mem(p) : resv[d] = h
  /\ rec' = [rec EXCEPT ![h][p] = [n |-> rec[h][p].n + 1, by |-> h,
                                   owner |-> h, rel |-> FALSE]]
  /\ UNCHANGED <<up, hung, net, path, encl, regs, resv, imported, pend, susp, addr, blk,
                 tk, tkWait, met, seenAgo, aliveAgo, unseen, guest, relPend, fcopy, faults, gave, beat, scanned, quiet, shown, moved, covered, based, took, rb, miss, rset, bbase, expd, gone>>

(* ---- Releases (12, 13, 14.1) ---- *)
(* The giver exports before the peer learns of the release (12.1, 13.2): *)
(* an export writes, so it needs a member that takes its writes. After a *)
(* lost path (14.1) it cannot export; it releases only once ZFS has      *)
(* suspended the pool, which then stays imported until it restarts.      *)
(* Releases happen at any moment: every trigger (a person's move, lost   *)
(* clients, a lost path) is covered.                                      *)
Release(h, p) ==
  /\ Agent(h) /\ rec[h][p].owner = h /\ p \in addr[h] /\ rec[h][p].n < MaxGen
  /\ p \notin pend[h]
  /\ p \in susp[h] \/ \E d \in Mem(p) : CanWrite(h, d)
  /\ rec' = [rec EXCEPT ![h][p] = [n |-> rec[h][p].n + 1, by |-> h,
                                   owner |-> Peer(h), rel |-> TRUE]]
  /\ gave' = [gave EXCEPT ![h] = @ \cup {p}]
  /\ IF PeerFirst
     THEN /\ relPend' = [relPend EXCEPT ![h] = @ \cup {p}]
          /\ UNCHANGED <<addr, imported, fcopy, regs, miss>>
     ELSE /\ addr' = [addr EXCEPT ![h] = @ \ {p}]
          /\ imported' = IF p \in susp[h] THEN imported
                         ELSE [imported EXCEPT ![h] = @ \ {p}]
          /\ fcopy' = IF p \in susp[h] THEN fcopy
                      ELSE [fcopy EXCEPT ![h] = @ \ {p}]
          (* 8.8: the export removes its key from members it does not hold, *)
          (* as Export does (review of 2026-12-11, J8).                     *)
          /\ regs' = IF KeepStrayKeys \/ p \in susp[h] THEN regs
                     ELSE [d \in Drives |-> IF d \in Stray(h, p) /\ ReachD(h, d)
                                            THEN regs[d] \ {h} ELSE regs[d]]
          /\ miss' = IF KeepStrayKeys \/ p \in susp[h] THEN miss
                     ELSE [miss EXCEPT ![h] = (@ \ Mem(p)) \cup {d \in Stray(h, p) : ~ReachD(h, d)}]
          /\ UNCHANGED relPend
  /\ UNCHANGED <<up, hung, net, path, encl, resv, pend, susp, blk, tk,
                 tkWait, met, seenAgo, aliveAgo, unseen, guest, faults, beat, scanned, quiet, shown, moved, covered, based, took, rb, rset, bbase, expd, gone>>
(* PeerFirst: the address goes only later.                                *)
FinishRelease(h, p) ==
  /\ p \in relPend[h] /\ Agent(h)
  /\ addr' = [addr EXCEPT ![h] = @ \ {p}]
  /\ relPend' = [relPend EXCEPT ![h] = @ \ {p}]
  /\ UNCHANGED <<up, hung, net, path, encl, regs, resv, imported, pend, susp, rec, blk,
                 tk, tkWait, met, seenAgo, aliveAgo, unseen, guest, fcopy, faults, gave, beat, scanned, quiet, shown, moved, covered, based, took, rb, miss, rset, bbase, expd, gone>>

(* ---- Handover through the drives: the invitation (13.2) ---- *)
(* With the networks down, the serving head's peer answers on one drive  *)
(* the serving head holds: it registers a guest key there and writes its  *)
(* slot. Only with no copy and no job of that pool, and no takeover of it *)
(* under way. Answers are allowed at any moment the networks are down and *)
(* the peer serves the pool, whatever the peer's client network says,    *)
(* which covers every invitation.                                         *)
Answer(r, d) ==
  /\ Agent(r) /\ ~net /\ ReachD(r, d) /\ guest[r] = {}
  /\ resv[d] = Peer(r) /\ r \notin regs[d] /\ PoolOf(d) \in addr[Peer(r)]
  /\ tk[r][PoolOf(d)] = "idle"
  /\ GuestAny \/ (PoolOf(d) \notin imported[r] /\ PoolOf(d) \notin pend[r])
  /\ regs' = [regs EXCEPT ![d] = @ \cup {r}]
  /\ guest' = [guest EXCEPT ![r] = {d}]
  /\ UNCHANGED <<up, hung, net, path, encl, resv, imported, pend, susp, addr, rec, blk,
                 tk, tkWait, met, seenAgo, aliveAgo, unseen, relPend, fcopy, faults, gave, beat, scanned, quiet, shown, moved, covered, based, took, rb, miss, rset, bbase, expd, gone>>
(* The guest removes its key once it has written (or the window ended).   *)
GuestOut(r) ==
  /\ Agent(r) /\ guest[r] # {}
  /\ \A d \in guest[r] : ReachD(r, d)
  /\ regs' = [d \in Drives |-> IF d \in guest[r] /\ resv[d] # r THEN regs[d] \ {r}
                                ELSE regs[d]]
  /\ guest' = [guest EXCEPT ![r] = {}]
  /\ UNCHANGED <<up, hung, net, path, encl, resv, imported, pend, susp, addr, rec, blk,
                 tk, tkWait, met, seenAgo, aliveAgo, unseen, relPend, fcopy, faults, gave, beat, scanned, quiet, shown, moved, covered, based, took, rb, miss, rset, bbase, expd, gone>>
(* The holder removes the peer's key registered beside its own: at the    *)
(* window's end (the guest key), or any stray key (9.2, 8.8).             *)
Evict(h, d) ==
  /\ ~KeepStrayKeys /\ Agent(h) /\ ReachD(h, d)
  /\ resv[d] = h /\ Peer(h) \in regs[d]
  /\ PoolOf(d) \in addr[h] \/ d \in guest[Peer(h)]
  /\ regs' = [regs EXCEPT ![d] = {h}]
  /\ guest' = [guest EXCEPT ![Peer(h)] = @ \ {d}]
  /\ UNCHANGED <<susp, up, hung, net, path, encl, resv, imported, pend, addr, rec, blk,
                 tk, tkWait, met, seenAgo, aliveAgo, unseen, relPend, fcopy, faults, gave, beat, scanned, quiet, shown, moved, covered, based, took, rb, miss, rset, bbase, expd, gone>>

(* ---- Takeover (11) ---- *)
(* By silence: claim with the next generation, the address to wait. Only  *)
(* on a fresh pass, and with no guest key of its own.                     *)
ClaimSilentG(h, p) ==
  /\ Agent(h) /\ ReachAny(h) /\ seenAgo[h] >= H /\ Fresh(h) /\ guest[h] = {}
  /\ tk[h][p] = "idle" /\ p \notin imported[h] /\ p \notin pend[h]
  \* A pool whose members are all h's already is claimed the same way: h
  \* holds no copy, job or take of it (above), so what is missing is the
  \* claim, the read-back and the import (11.1, 15.2; 2026-12-11: excluding
  \* it left a head that came back alone unable to serve its own pool,
  \* MC_progress_clear; ha-scenarios note 14).
  /\ (TakeBack \/ p \notin gave[h])        \* a release is final until the peer held it (13.5)
  /\ rec[h][p].n < MaxGen
ClaimSilent(h, p) ==
  /\ ClaimSilentG(h, p)
  /\ rec' = [rec EXCEPT ![h][p] = [n |-> rec[h][p].n + 1, by |-> h,
                                   owner |-> h, rel |-> FALSE]]
  /\ expd' = [expd EXCEPT ![h] = @ \ {p}]
  /\ tk' = [tk EXCEPT ![h][p] = "claimed"]
  /\ tkWait' = [tkWait EXCEPT ![h][p] = TRUE]
  /\ UNCHANGED <<up, hung, net, path, encl, regs, resv, imported, pend, susp, addr, blk,
                 met, seenAgo, aliveAgo, unseen, guest, relPend, fcopy, faults, gave, beat, scanned, quiet, shown, moved, covered, based, took, miss, rset, bbase, gone>>
  /\ rb' = [rb EXCEPT ![h] = @ \ Mem(p)]   \* and the step it was made for
(* Given: the peer released it to h (its record says so). No waits. It   *)
(* claims the next generation (13.3), whatever its client network says.   *)
TakeReleased(h, p) ==
  /\ Agent(h) /\ ReachAny(h) /\ met[h] /\ rec[h][p].owner = h /\ rec[h][p].rel /\ guest[h] = {}
  /\ tk[h][p] = "idle" /\ p \notin imported[h] /\ p \notin pend[h]
  /\ rec[h][p].n < MaxGen
  /\ rec' = [rec EXCEPT ![h][p] = [n |-> rec[h][p].n + 1, by |-> h,
                                   owner |-> h, rel |-> FALSE]]
  /\ expd' = [expd EXCEPT ![h] = @ \ {p}]
  /\ tk' = [tk EXCEPT ![h][p] = "claimed"]
  /\ tkWait' = [tkWait EXCEPT ![h][p] = FALSE]
  /\ UNCHANGED <<up, hung, net, path, encl, regs, resv, imported, pend, susp, addr, blk,
                 met, seenAgo, aliveAgo, unseen, guest, relPend, fcopy, faults, gave, beat, scanned, quiet, shown, moved, covered, based, took, miss, rset, bbase, gone>>
  /\ rb' = [rb EXCEPT ![h] = @ \ Mem(p)]   \* and the step it was made for
(* Its own pool, in contact with its peer, whose fresh report says it    *)
(* does not hold the pool (15.2; decision 27). Mutant StaleOwn: on a     *)
(* merge from the past, without the peer's fresh report.                 *)
ServeOwn(h, p) ==
  /\ Agent(h) /\ ReachAny(h) /\ met[h] /\ guest[h] = {}
  /\ OwnOK(h, p)
  /\ rec[h][p].owner = h /\ ~rec[h][p].rel
  /\ tk[h][p] = "idle" /\ p \notin imported[h] /\ p \notin pend[h]
  /\ tk' = [tk EXCEPT ![h][p] = IF OwnPreempts THEN "claimed" ELSE "own"]
  /\ tkWait' = [tkWait EXCEPT ![h][p] = FALSE]
  /\ UNCHANGED <<up, hung, net, path, encl, regs, resv, imported, pend, susp, addr,
                 rec, blk, met, seenAgo, aliveAgo, unseen, guest, relPend, fcopy, faults, gave, beat, scanned, quiet, shown, moved, covered, based, took, miss, rset, bbase, expd, gone>>
  /\ rb' = [rb EXCEPT ![h] = @ \ Mem(p)]   \* and the step it was made for

(* A takeover by silence of a pool with a member outside Persist touches *)
(* the drives only after the old head's deadline, on a fresh pass (11.2, *)
(* 11.3): by then the old head has been restarted by its watchdog, so no *)
(* stale copy remains to write when those drives forget their            *)
(* reservations. Where every member keeps them, the preempt fences the   *)
(* old copy for good.                                                     *)
DriveWait(h, p) == ~NoDriveWait /\ \E d \in Mem(p) : d \notin Persist \/ (~MissingNoWait /\ ~ReachD(h, d))
(* A take of a released pool goes on without the waits until it finds a  *)
(* member it preempted in this takeover held by another, or unreserved: *)
(* the release is then spent for the rest of the takeover, holding every *)
(* member again included, and it goes on with the waits (13.3; argument *)
(* W2; review 6, X1). It finds that out by its own reads: a read-back    *)
(* (ReadBack) or the preempt that takes the member again (Pre, ReTake).  *)
NoWait(h, p) == ~tkWait[h][p]
RegG(h, p, d) ==
  /\ Agent(h) /\ ReachD(h, d) /\ tk[h][p] \in {"claimed", "own"} /\ d \in Mem(p) /\ h \notin regs[d]
  /\ p \notin pend[h] /\ p \notin ended[h]
  /\ \/ NoWait(h, p) \/ NoAddrWait \/ ~DriveWait(h, p)
     \/ Expired(h, p)
  /\ rec[h][p].owner = h
  /\ tk[h][p] = "own" => resv[d] # Peer(h) /\ OwnOK(h, p)
Reg(h, p, d) ==
  /\ RegG(h, p, d)
  /\ regs' = [regs EXCEPT ![d] = @ \cup {h}]
  (* Registering again on a member it took: it lost that member, so the   *)
  (* release is spent; and any read of the member made before a command  *)
  (* this head sends it is no longer the one to rely on (8.4; review 7).  *)
  /\ tkWait' = IF tk[h][p] = "claimed" /\ Spent(h, d) THEN [tkWait EXCEPT ![h][p] = TRUE] ELSE tkWait
  /\ rb' = [rb EXCEPT ![h] = @ \ Cmd(p, d)]
  /\ UNCHANGED <<up, hung, net, path, encl, resv, imported, pend, susp, addr, rec, blk,
                 tk, met, seenAgo, aliveAgo, unseen, guest, relPend, fcopy, faults, gave, beat, scanned, quiet, shown, moved, covered, based, took, miss, rset, bbase, expd, gone>>
PreG(h, p, d) ==
  /\ Agent(h) /\ ReachD(h, d) /\ tk[h][p] \in {"claimed", "own"} /\ d \in Mem(p) /\ h \in regs[d]
  /\ p \notin pend[h] /\ p \notin ended[h]
  /\ rec[h][p].owner = h
  /\ tk[h][p] = "own" => resv[d] # Peer(h) /\ OwnOK(h, p)
  (* A take that rests on silence is still valid at its first preempt (11.2; *)
  (* argument W5); a spent release goes on with the waits (W2).            *)
  (* The first preempt is this takeover's own, whatever it held before   *)
  (* (a reservation kept across a restart is not one; review 6, X3).      *)
  /\ (tk[h][p] = "claimed" /\ (tkWait[h][p] \/ Spent(h, d))) =>
        /\ took[h] \cap Mem(p) = {} => (seenAgo[h] >= H /\ Fresh(h))
        /\ NoAddrWait \/ ~DriveWait(h, p) \/ Expired(h, p)
Pre(h, p, d) ==
  /\ PreG(h, p, d)
  /\ tkWait' = IF tk[h][p] = "claimed" /\ Spent(h, d) THEN [tkWait EXCEPT ![h][p] = TRUE] ELSE tkWait
  /\ took' = IF tk[h][p] = "claimed" THEN [took EXCEPT ![h] = @ \cup {d}] ELSE took
  /\ regs' = [regs EXCEPT ![d] = {h}] /\ resv' = [resv EXCEPT ![d] = h]
  /\ moved' = IF resv[d] # h THEN [moved EXCEPT ![Peer(h)][d] = TRUE] ELSE moved   \* a new holder is a sign of life (10.3)
  /\ guest' = [g \in Heads |-> guest[g] \ {d}]
  /\ UNCHANGED <<susp, up, hung, net, path, encl, imported, pend, addr, rec, blk, tk,
                 met, seenAgo, aliveAgo, relPend, fcopy, faults, gave, beat, scanned, quiet, shown, unseen, covered, based, miss, rset, bbase, expd, gone>>
  /\ rb' = [rb EXCEPT ![h] = @ \ Cmd(p, d)]
(* The agent queues the import only while alive (10.5), after reading    *)
(* every member back (8.4). The middleware runs it later.                *)
ImportG(h, p) ==
  /\ Settled(h)
  /\ Agent(h) /\ tk[h][p] \in {"claimed", "own"} /\ rec[h][p].owner = h
  /\ p \notin pend[h] /\ p \notin imported[h]
  /\ guest[h] = {}                \* no import while a guest key may be out (review 4, U4)
  /\ p \notin ended[h]
  /\ Alive(h) \/ NoLiveness
  /\ tk[h][p] = "own" => OwnOK(h, p)
  /\ NoReadBack \/ ReadAll(h, p)
  (* A take that rests on silence waits for the old head's deadline      *)
  (* before the import wherever a wait is owed now: a member lost after   *)
  (* its first preempt owes it as one missing from the start does (11.2,  *)
  (* step 6; review of 2026-12-09, G1).                                   *)
  /\ (tk[h][p] = "claimed" /\ tkWait[h][p] /\ ~LateMissNoWait) =>
        NoAddrWait \/ ~DriveWait(h, p) \/ Expired(h, p)
Import(h, p) ==
  /\ ImportG(h, p)
  /\ pend' = [pend EXCEPT ![h] = @ \cup {p}] /\ rb' = [rb EXCEPT ![h] = @ \ Mem(p)]
  /\ miss' = [miss EXCEPT ![h] = (@ \ Mem(p)) \cup (Mem(p) \ Reached(h, p))]
  /\ UNCHANGED <<up, hung, net, path, encl, regs, resv, imported, susp, addr, rec, blk,
                 tk, tkWait, met, seenAgo, aliveAgo, unseen, guest, relPend, fcopy, faults, gave, beat, scanned, quiet, shown, moved, covered, based, took, rset, bbase, expd, gone>>
(* The job runs, agent or not; it opens the pool if a member takes this   *)
(* head's writes. If the takeover was abandoned meanwhile, the pool is    *)
(* imported all the same, and exported later.                             *)
ImportDoneG(h, p) ==
  /\ up[h] /\ p \in pend[h]
  /\ \E d \in Mem(p) : CanWrite(h, d)
ImportDone(h, p) ==
  /\ ImportDoneG(h, p)
  /\ imported' = [imported EXCEPT ![h] = @ \cup {p}]
  /\ pend' = [pend EXCEPT ![h] = @ \ {p}]
  /\ susp' = [susp EXCEPT ![h] = @ \ {p}]
  /\ tk' = [tk EXCEPT ![h][p] = CASE @ = "own" -> "ownImported"
                                  [] @ = "claimed" -> "imported"
                                  [] OTHER -> @]
  /\ UNCHANGED <<up, hung, net, path, encl, regs, resv, addr, rec, blk, tkWait,
                 met, seenAgo, aliveAgo, unseen, guest, relPend, fcopy, faults, gave, beat, scanned, quiet, shown, moved, covered, based, took, rb, miss, rset, bbase, expd, gone>>
(* The job fails for certain: no member takes this head's writes.        *)
ImportFail(h, p) ==
  /\ up[h] /\ p \in pend[h]
  /\ \A d \in Mem(p) : ~CanWrite(h, d)
  /\ pend' = [pend EXCEPT ![h] = @ \ {p}]
  /\ UNCHANGED <<up, hung, net, path, encl, regs, resv, imported, susp, addr, rec, blk,
                 tk, tkWait, met, seenAgo, aliveAgo, unseen, guest, relPend, fcopy, faults, gave, beat, scanned, quiet, shown, moved, covered, based, took, rb, miss, rset, bbase, expd, gone>>
RaiseG(h, p) ==
  /\ Settled(h)
  /\ Agent(h) /\ (Alive(h) \/ NoLiveness)
  /\ tk[h][p] \in {"imported", "ownImported"} /\ rec[h][p].owner = h /\ p \notin susp[h]
  /\ tk[h][p] = "ownImported" => OwnOK(h, p)
  /\ NoWait(h, p) \/ NoAddrWait \/ Expired(h, p)
  /\ NoReadBack \/ ReadServe(h, p)   \* the fence read back before the address (argument W3)
Raise(h, p) ==
  /\ RaiseG(h, p)
  /\ addr' = [addr EXCEPT ![h] = @ \cup {p}] /\ rb' = [rb EXCEPT ![h] = @ \ Mem(p)]
  /\ tk' = [tk EXCEPT ![h][p] = "idle"] /\ took' = [took EXCEPT ![h] = @ \ Mem(p)]
  /\ UNCHANGED <<up, hung, net, path, encl, regs, resv, imported, pend, susp, rec, blk,
                 tkWait, met, seenAgo, aliveAgo, unseen, guest, relPend, fcopy, faults, gave, beat, scanned, quiet, shown, moved, covered, based, miss, rset, bbase, expd, gone>>
(* A takeover is abandoned when its record no longer names this head, or  *)
(* (by silence, before its first preempt) when it sees a sign of life.    *)
(* It removes its key from members it does not hold (11.6); one it cannot *)
(* reach stays marked on its boot disk and comes off once reached, so an *)
(* ended takeover does not hold the pool while a member is out of reach   *)
(* (review of 2026-12-11, J8).                                             *)
Abandon(h, p) ==
  /\ Agent(h)
  /\ \/ tk[h][p] \in {"claimed", "own"} /\ rec[h][p].owner # h
     \/ tk[h][p] \in {"own", "ownImported"} /\ ~OwnOK(h, p)
     \/ /\ tk[h][p] = "claimed" /\ tkWait[h][p] /\ seenAgo[h] < H
        /\ took[h] \cap Mem(p) = {}
     \/ tk[h][p] = "claimed" /\ p \in ended[h]
  /\ tk' = [tk EXCEPT ![h][p] = "idle"] /\ took' = [took EXCEPT ![h] = @ \ Mem(p)]
  /\ regs' = IF KeepStrayKeys THEN regs
             ELSE [d \in Drives |-> IF d \in Mem(p) /\ resv[d] # h /\ ReachD(h, d)
                                    THEN regs[d] \ {h} ELSE regs[d]]
  /\ miss' = IF KeepStrayKeys THEN miss
             ELSE [miss EXCEPT ![h] = @ \cup {d \in Mem(p) : h \in regs[d] /\ resv[d] # h
                                                              /\ ~ReachD(h, d)}]
  /\ UNCHANGED <<up, hung, net, path, encl, resv, imported, pend, susp, addr,
                 rec, blk, tkWait, met, seenAgo, aliveAgo, unseen, guest, relPend, fcopy, faults, gave, beat, scanned, quiet, shown, moved, covered, based, rb, rset, bbase, expd, gone>>

(* ---- Faults and repairs ---- *)
Fault == faults < MaxFaults
FaultOf(k) == k \in FaultKinds /\ Fault
(* A restart ends every queued job and every copy in the kernel.          *)
CrashEffects(h) ==
  /\ up' = [up EXCEPT ![h] = FALSE] /\ hung' = [hung EXCEPT ![h] = FALSE]
  /\ imported' = [imported EXCEPT ![h] = {}] /\ susp' = [susp EXCEPT ![h] = {}]
  /\ pend' = [pend EXCEPT ![h] = {}] /\ fcopy' = [fcopy EXCEPT ![h] = {}]
  /\ addr' = [addr EXCEPT ![h] = {}]
  /\ tk' = [tk EXCEPT ![h] = [p \in Pools |-> "idle"]]
  /\ relPend' = [relPend EXCEPT ![h] = {}]
  /\ took' = [took EXCEPT ![h] = {}] /\ rb' = [rb EXCEPT ![h] = {}]
  /\ miss' = [miss EXCEPT ![h] = {}] /\ expd' = [expd EXCEPT ![h] = {}]
  /\ UNCHANGED <<net, path, encl, regs, resv, rec, blk, tkWait, met, seenAgo, aliveAgo,
                 unseen, guest, gave, beat, scanned, quiet, shown, moved, covered, based, rset, bbase, gone>>
Crash(h) == up[h] /\ FaultOf("crash") /\ CrashEffects(h) /\ faults' = faults + 1
(* The watchdog resets a head whose agent hung, or which stopped being    *)
(* alive while it holds a pool (imported or a job queued): an idle head   *)
(* keeps petting (10.5). Found 2026-12-11 by the progress check: resetting *)
(* idle heads too let the two reset each other in turn, neither serving.  *)
WatchdogReset(h) ==
  /\ ~NoLiveness /\ up[h] /\ (hung[h] \/ (Holding(h) /\ ~Alive(h)))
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
Restart(h) ==
  /\ ~up[h]
  /\ up' = [up EXCEPT ![h] = TRUE]
  /\ quiet' = [quiet EXCEPT ![h] = 2]
  /\ regs' = IF KeepStrayKeys THEN regs
             ELSE [d \in Drives |-> IF resv[d] # h /\ ReachD(h, d) THEN regs[d] \ {h} ELSE regs[d]]
  /\ miss' = IF KeepStrayKeys THEN miss
             ELSE [miss EXCEPT ![h] = {d \in Drives : h \in regs[d] /\ resv[d] # h /\ ~ReachD(h, d)}]
  (* A guest key still out on a drive it cannot reach keeps its mark: it   *)
  (* gains nothing until that key is read back gone (13.2; review of      *)
  (* 2026-12-11, J8).                                                     *)
  /\ guest' = IF KeepStrayKeys THEN guest
              ELSE [guest EXCEPT ![h] = {d \in @ : h \in regs[d] /\ ~ReachD(h, d)}]
  /\ met' = [met EXCEPT ![h] = FALSE]
  /\ seenAgo' = [seenAgo EXCEPT ![h] = 0] /\ aliveAgo' = [aliveAgo EXCEPT ![h] = 0]
  /\ unseen' = [unseen EXCEPT ![h] = [d \in Drives |-> FALSE]]
  /\ moved' = [moved EXCEPT ![h] = [d \in Drives |-> FALSE]]
  /\ based' = [based EXCEPT ![h] = [d \in Drives |-> FALSE]]
  /\ bbase' = [bbase EXCEPT ![h] = [d \in Drives |-> FALSE]]
  /\ rset' = [rset EXCEPT ![h] = {}] /\ expd' = [expd EXCEPT ![h] = {}]
  /\ shown' = [shown EXCEPT ![h] = FALSE] /\ covered' = [covered EXCEPT ![h] = FALSE]
  /\ UNCHANGED <<hung, net, path, encl, resv, imported, pend, susp, addr, rec, blk,
                 tk, tkWait, relPend, fcopy, faults, gave, beat, scanned, took, rb, gone>>
Hang(h) ==
  /\ Agent(h) /\ FaultOf("hang") /\ hung' = [hung EXCEPT ![h] = TRUE] /\ faults' = faults + 1
  /\ tkWait' = [tkWait EXCEPT ![h] = [p \in Pools |-> @[p] \/ tk[h][p] \in {"claimed", "imported"}]]
  /\ UNCHANGED <<up, net, path, encl, regs, resv, imported, pend, susp, addr, rec, blk,
                 tk, met, seenAgo, aliveAgo, unseen, guest, relPend, fcopy, gave, beat, scanned, quiet, shown, moved, covered, based, took, rb, miss, rset, bbase, expd, gone>>
Unhang(h) ==
  /\ up[h] /\ hung[h] /\ hung' = [hung EXCEPT ![h] = FALSE]
  /\ quiet' = [quiet EXCEPT ![h] = 2] /\ shown' = [shown EXCEPT ![h] = FALSE]
  /\ UNCHANGED <<up, net, path, encl, regs, resv, imported, pend, susp, addr, rec, blk,
                 tk, tkWait, met, seenAgo, aliveAgo, unseen, guest, relPend, fcopy, faults, gave, beat, scanned, moved, covered, based, took, rb, miss, rset, bbase, expd, gone>>
NetCut == net /\ FaultOf("net") /\ net' = FALSE /\ faults' = faults + 1
  /\ UNCHANGED <<up, hung, path, encl, regs, resv, imported, pend, susp, addr, rec, blk,
                 tk, tkWait, met, seenAgo, aliveAgo, unseen, guest, relPend, fcopy, gave, beat, scanned, quiet, shown, moved, covered, based, took, rb, miss, rset, bbase, expd, gone>>
NetHeal == ~net /\ net' = TRUE
  /\ UNCHANGED <<up, hung, path, encl, regs, resv, imported, pend, susp, addr, rec, blk,
                 tk, tkWait, met, seenAgo, aliveAgo, unseen, guest, relPend, fcopy, faults, gave, beat, scanned, quiet, shown, moved, covered, based, took, rb, miss, rset, bbase, expd, gone>>
(* A head loses its path to some drives (a cable or expander: all of     *)
(* them; a port or slot: some), one fault; each comes back on its own.   *)
PathCut(h, X) ==
  /\ X # {} /\ X \subseteq path[h] /\ FaultOf("path") /\ faults' = faults + 1
  /\ path' = [path EXCEPT ![h] = @ \ X]
  /\ AcceptedWindow \/ ~ForeignWindow(path')
  /\ UNCHANGED <<susp, up, hung, net, encl, regs, resv, imported, pend, addr, rec, blk,
                 tk, tkWait, met, seenAgo, aliveAgo, unseen, guest, relPend, fcopy, gave, beat, scanned, quiet, shown, moved, covered, based, took, rb, miss, rset, bbase, expd, gone>>
(* A drive dies: neither head reaches it, one fault. It may come back   *)
(* later, to either head (PathHeal), with the reservation it had.         *)
DriveDie(d) ==
  /\ DeadDrive /\ FaultOf("die") /\ faults' = faults + 1
  /\ \E h \in Heads : d \in path[h]
  /\ path' = [h \in Heads |-> path[h] \ {d}]
  /\ UNCHANGED <<susp, up, hung, net, encl, regs, resv, imported, pend, addr, rec, blk,
                 tk, tkWait, met, seenAgo, aliveAgo, unseen, guest, relPend, fcopy, gave, beat, scanned, quiet, shown, moved, covered, based, took, rb, miss, rset, bbase, expd, gone>>
(* 9.2 (2026-12-09): a member h imported its pool without returns still  *)
(* carrying the peer's old key; h preempts it, on the peer's fresh report *)
(* that it does not hold the pool (15.2), and reads it back later.        *)
ReclaimMissing(h, p, d) ==
  /\ Agent(h) /\ ReachD(h, d) /\ d \in Mem(p) /\ d \in miss[h]
  /\ rec[h][p].owner = h /\ p \in imported[h] /\ resv[d] = Peer(h)
  /\ OwnOK(h, p)
  /\ regs' = [regs EXCEPT ![d] = {h}] /\ resv' = [resv EXCEPT ![d] = h]
  /\ moved' = [moved EXCEPT ![Peer(h)][d] = TRUE]
  /\ guest' = [g \in Heads |-> guest[g] \ {d}]
  /\ miss' = [miss EXCEPT ![h] = @ \ {d}]
  /\ rb' = [rb EXCEPT ![h] = @ \ Cmd(p, d)]
  /\ UNCHANGED <<susp, up, hung, net, path, encl, imported, pend, addr, rec, blk, tk, tkWait,
                 met, seenAgo, aliveAgo, unseen, relPend, fcopy, faults, gave, beat, scanned, quiet, shown, covered, based, took, rset, bbase, expd, gone>>
PathHeal(h, d) ==
  /\ d \notin path[h] /\ path' = [path EXCEPT ![h] = @ \cup {d}]
  /\ AcceptedWindow \/ ~ForeignWindow(path')
  /\ UNCHANGED <<up, hung, net, encl, regs, resv, imported, pend, susp, addr, rec, blk,
                 tk, tkWait, met, seenAgo, aliveAgo, unseen, guest, relPend, fcopy, faults, gave, beat, scanned, quiet, shown, moved, covered, based, took, rb, miss, rset, bbase, expd, gone>>
(* The enclosure loses power: every drive keeps its reservation (a short *)
(* outage), or the drives outside Persist lose theirs. Not while a copy  *)
(* TrueNAS imported by itself is still there (section 20, exclusions).   *)
EnclOff(keep) ==
  /\ encl /\ FaultOf("encl") /\ faults' = faults + 1
  /\ encl' = FALSE
  /\ IF keep \/ Drives \subseteq Persist THEN UNCHANGED <<regs, resv, guest, rset, bbase, expd, gone>>
     ELSE /\ \A h \in Heads : fcopy[h] = {}
          /\ regs' = [d \in Drives |-> IF d \in Persist THEN regs[d] ELSE {}]
          /\ resv' = [d \in Drives |-> IF d \in Persist THEN resv[d] ELSE None]
          /\ guest' = [h \in Heads |-> guest[h] \cap Persist]
  /\ UNCHANGED <<up, hung, net, path, imported, pend, susp, addr, rec, blk, tk, tkWait,
                 met, seenAgo, aliveAgo, unseen, relPend, fcopy, gave, beat, scanned, quiet, shown, moved, covered, based, took, rb, miss, rset, bbase, expd, gone>>
EnclOn == ~encl /\ encl' = TRUE
  /\ UNCHANGED <<up, hung, net, path, regs, resv, imported, pend, susp, addr, rec, blk,
                 tk, tkWait, met, seenAgo, aliveAgo, unseen, guest, relPend, fcopy, faults, gave, beat, scanned, quiet, shown, moved, covered, based, took, rb, miss, rset, bbase, expd, gone>>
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
  /\ UNCHANGED <<up, hung, net, path, encl, regs, resv, pend, susp, addr, rec, blk, tk,
                 tkWait, met, seenAgo, aliveAgo, unseen, guest, relPend, gave, beat, scanned, quiet, shown, moved, covered, based, took, rb, miss, rset, bbase, expd, gone>>

Act ==
  \/ NetBeat \/ NetCut \/ NetHeal \/ EnclOn \/ \E d \in Drives : DriveDie(d)
  \/ \E k \in BOOLEAN : EnclOff(k)
  \/ \E h \in Heads :
       \/ DiskBeat(h) \/ Scan(h) \/ StopNotAlive(h) \/ WatchdogReset(h)
       \/ Crash(h) \/ Restart(h) \/ Hang(h) \/ Unhang(h) \/ GuestOut(h)
       \/ \E X \in SUBSET Drives : PathCut(h, X)
       \/ \E d \in Drives : PathHeal(h, d) \/ Answer(h, d) \/ Evict(h, d) \/ DropKey(h, d)
       \/ \E p \in Pools :
            \/ KeyGone(h, p) \/ Export(h, p) \/ Clear(h, p) \/ Resume(h, p)
            \/ Suspend(h, p) \/ Reclaim(h, p)
            \/ Release(h, p) \/ FinishRelease(h, p)
            \/ ClaimSilent(h, p) \/ TakeReleased(h, p) \/ ServeOwn(h, p)
            \/ Import(h, p) \/ ImportDone(h, p) \/ ImportFail(h, p)
            \/ Raise(h, p) \/ Abandon(h, p) \/ ForeignImport(h, p)
            \/ \E d \in Mem(p) : Reg(h, p, d) \/ Pre(h, p, d)
                                 \/ ReReg(h, p, d) \/ ReTake(h, p, d)
                                 \/ ReadBack(h, d) \/ ReclaimMissing(h, p, d)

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
                               \/ (tkWait[h][p] /\ took[h] \cap Mem(p) = {}
                                   /\ seenAgo'[h] < seenAgo[h])
                               \/ (tick /\ ~LapseGoesOn /\ took[h] \cap Mem(p) # {}
                                   /\ ~Alive(h)))}]
Next == \/ Tick /\ LostNext /\ EndNext(TRUE)
        \/ Act /\ LostNext /\ EndNext(FALSE)

Spec == Init /\ [][Next]_vars

(* ---- Properties ---- *)
(* No pool can take writes from both heads.                               *)
NoDualWriter == \A p \in Pools : ~(Writable("a", p) /\ Writable("b", p))
(* No pool's address is up on both heads.                                 *)
NoDualAddress == \A p \in Pools : ~(p \in addr["a"] /\ p \in addr["b"])

(* ---- Claims of the safety argument ---- *)
(* From docs/reviews/shared-storage-safety-argument.md: each claim as a  *)
(* state predicate, so a broken step fails before two writers or two     *)
(* addresses do. Checked by MC_shared_claims.cfg.                         *)
HolderRegistered == \A d \in Drives : resv[d] = None \/ resv[d] \in regs[d]
(* Amended 2026-12-09: or a member h took its pool without (it lost its  *)
(* path after registering there); h preempts it when it comes back       *)
(* (9.2), and the peer, having released or been taken over, does not     *)
(* write it meanwhile.                                                    *)
ExtraKeyAccounted ==
  \A h \in Heads, d \in Drives :
    (up[h] /\ resv[d] = Peer(h) /\ h \in regs[d]) =>
      (d \in guest[h] \/ tk[h][PoolOf(d)] \in {"claimed", "own"} \/ d \in miss[h])
GuestExcludesCopy ==
  \A h \in Heads, d \in Drives : d \in guest[h] => PoolOf(d) \notin (imported[h] \cup pend[h])
JobNotAlsoImported == \A h \in Heads : pend[h] \cap imported[h] = {}
EvidenceThisTick ==
  \A h \in Heads : /\ covered[h] => scanned[h]
                   /\ shown[h] => aliveAgo[h] = 0
LocalExpiry ==
  \A h \in Heads :
    /\ addr[h] # {} => aliveAgo[h] <= L + Max(S, W)
    /\ ((imported[h] \ fcopy[h]) \cup pend[h]) # {} => aliveAgo[h] <= L + W
GainNeedsTwoPeriods ==
  \A h \in Heads, p \in Pools :
    (ImportG(h, p) \/ ClearG(h, p) \/ RaiseG(h, p) \/ ResumeG(h, p))
      => quiet[h] = 0
RunnableJobHasNoOtherWriter ==
  \A h \in Heads, p \in Pools : ImportDoneG(h, p) => ~Writable(Peer(h), p)
AddressCanRiseAlone ==
  \A h \in Heads, p \in Pools : (RaiseG(h, p) \/ ResumeG(h, p)) => p \notin addr[Peer(h)]
(* A release not yet spent (by the history, not by the take's own mark)  *)
(* still covers every step of the take, to the address.                  *)
ReleaseStillCoversFence ==
  \A h \in Heads, p \in Pools :
    (tk[h][p] \in {"claimed", "imported"} /\ ~tkWait[h][p] /\ p \notin lost[h]
     /\ (RaiseG(h, p) \/ \E d \in Mem(p) : RegG(h, p, d) \/ PreG(h, p, d)))
      => p \notin addr[Peer(h)]
(* Holding every member again after losing one never restores the        *)
(* release (review 6, X1).                                                *)
ReheldReleaseSpent ==
  \A h \in Heads, p \in Pools :
    (p \in lost[h] /\ \A d \in Mem(p) : resv[d] = h) => tkWait[h][p]
PublishedGiverDown ==
  \A h \in Heads, p \in Pools : (p \in gave[h] /\ rec[h][p].rel /\ rec[h][p].by = h) => p \notin addr[h]
OneMeaningPerVersion ==
  \A p \in Pools :
    LET es == {rec[h][p] : h \in Heads} \cup {blk[h][p] : h \in Heads}
    IN \A e, f \in es : (e.n = f.n /\ e.by = f.by) => e = f
FirstPreemptStillSilent ==
  \A h \in Heads, p \in Pools :
    (tk[h][p] = "claimed" /\ tkWait[h][p] /\ took[h] \cap Mem(p) = {}
     /\ \E d \in Mem(p) : PreG(h, p, d)) => (seenAgo[h] >= H /\ Fresh(h))
SilentClaimExcludesImmediateGain ==
  \A r \in Heads, p \in Pools :
    LET q == Peer(r) IN
    (ClaimSilentG(r, p) /\ seenAgo[r] >= Aw /\ quiet[q] = 0)
      => ~(ImportG(q, p) \/ RaiseG(q, p) \/ ResumeG(q, p))

=============================================================================
