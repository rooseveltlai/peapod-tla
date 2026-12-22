--------------------------- MODULE MC_serverbeat ----------------------------
(* Rotation orders for ServerBeat's configurations (a .cfg cannot hold a  *)
(* tuple).                                                                 *)
EXTENDS ServerBeat
CONSTANTS x, y, z, e
Ord3 == <<x, y, e>>
Ord4 == <<x, y, z, e>>
(* Witness, expected violated: T takes the pool by the slow path (with   *)
(* TFromO = FALSE no other route is open). SharedDisk's settle runs leave *)
(* this route to ServerBeat (Blocked, 2026-12-17); this shows it is open. *)
NoSlowTake == ~took
=============================================================================
