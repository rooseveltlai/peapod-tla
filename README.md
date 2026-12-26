# peapod-tla

TLA+ models of Peapod's shared-storage protocol: high availability for
TrueNAS on two servers cabled to one enclosure of dual-ported drives,
fenced by SCSI-3 persistent reservations, with heartbeats on both
networks and on the drives.

The protocol documents live in Peapod's main repository, which is not
public yet. Each model's comments name the protocol sections it checks.

## The models

- `SharedDisk.tla`: the protocol. Its configurations `MC_shared_*.cfg`
  check that two servers never write one pool or publish one address;
  `MC_s*.cfg` start from one major failure (a crash, a hang, a network
  cut, a lost path, a dead drive, the shelf's power, a planned move),
  and `MC_set*.cfg` check that the pool comes back. Mutants drop one
  rule; those listed in `ci/checks.tsv` must fail
  (`MC_s5_hang_noliveness.cfg`, for example).
- `MC_progress.tla`: whether a pool that ZFS could run is brought up.
- `StaleTake.tla`: a takeover starts from the newest data.
- `SetChange.tla`: the steps that change a pool's heartbeat drives.
- `LiveW.tla`: a serving head stays alive by landing its heartbeat on a
  drive holding its newest data.

## Checks

`ci/checks.tsv` lists the checks GitHub Actions runs on every push, each
with the result it must show: `pass`, or the invariant a mutant must
break. The small models run to the end; the main model gets time-boxed
quick checks, which show nothing beyond the depth they reach. The long
complete runs need more memory than a hosted runner has and are run
elsewhere.

To run one check locally, with TLC 1.7.4:

    TLA2TOOLS=/path/to/tla2tools.jar ci/run-check.sh MC_livew_mirror.cfg LiveW.tla full 30 pass

## Licence

AGPL-3.0, as Peapod.
