----------------------------- MODULE FreshWord -----------------------------
(***************************************************************************)
(* A targeted model (2026-12-26) of the fresh answer (15.2): B asks A     *)
(* whether A holds a pool, A answers "not held" and promises to queue no  *)
(* import of it for a while, and B takes a step (reserving, importing,    *)
(* raising the address) on that answer. The protocol's claim: whenever B  *)
(* acts on "not held", it is still true. Here, in real time, with         *)
(* messages slow (up to Dm + 1 ticks), lost, reordered, a link cut per    *)
(* direction, and each head's monotonic clock up to Dr ticks from real    *)
(* time. A is adversarial: it queues an import the moment no promise of   *)
(* its own stops it (its other routes, silence and starts, take far       *)
(* longer than 2R; SharedDisk.tla checks them).                           *)
(* The rules modelled:                                                     *)
(*   - each request has its own number, repeated on every retry; the      *)
(*     window R counts from the number's first send, by B's clock; an     *)
(*     answer naming another number is ignored;                            *)
(*   - A answers from its own state and holds the promise until B says    *)
(*     done or abandoned, or, by A's clock, 2R after it answered (the     *)
(*     contact-lost case; a heartbeat still listing the request only      *)
(*     lengthens it, so it is left out: the worst case);                  *)
(*   - B's notice of done or abandoned may be lost.                       *)
(* Mutants: WinFromAnswer (the window counts from the answer's arrival),  *)
(* RetryNewWindow (each retry starts a new window), AnyAnswer (an answer  *)
(* to another request is used), HoldR (A holds R, not 2R).                *)
(***************************************************************************)
EXTENDS Integers, FiniteSets

CONSTANTS R, Dm, Dr, K, MaxT, WinFromAnswer, RetryNewWindow, AnyAnswer, HoldR

VARIABLES now, clk, lab, lba, cab, cba, first, got, st, ans, hold, aImp, bSteps, bad

vars == <<now, clk, lab, lba, cab, cba, first, got, st, ans, hold, aImp, bSteps, bad>>

Ks == 1..K
Hold == IF HoldR THEN R ELSE 2 * R

Init ==
  /\ now = 0 /\ clk = [h \in {"A", "B"} |-> 0]
  /\ lab = TRUE /\ lba = TRUE /\ cab = {} /\ cba = {}
  /\ first = [k \in Ks |-> -1]       \* B's clock at the number's first send
  /\ got = [k \in Ks |-> -1]         \* B's clock when a "not held" answer to k arrived
  /\ st = [k \in Ks |-> "none"]      \* none, open, done, abandoned
  /\ ans = [k \in Ks |-> -1] /\ hold = [k \in Ks |-> FALSE]
  /\ aImp = FALSE /\ bSteps = 0 /\ bad = FALSE

(* Links: a cut loses what is in flight; a cut may heal.                 *)
Cut == \E d \in {"ab", "ba"} :
         /\ lab' = (lab /\ d # "ab") /\ lba' = (lba /\ d # "ba")
         /\ cab' = IF d = "ab" THEN {} ELSE cab
         /\ cba' = IF d = "ba" THEN {} ELSE cba
         /\ UNCHANGED <<now, clk, first, got, st, ans, hold, aImp, bSteps, bad>>
Heal == (~lab \/ ~lba) /\ lab' = TRUE /\ lba' = TRUE
        /\ UNCHANGED <<now, clk, cab, cba, first, got, st, ans, hold, aImp, bSteps, bad>>

Arrive(c, dl) == /\ dl \subseteq c /\ \A m \in c : m.age = Dm => m \in dl
Age(c, dl) == {[m EXCEPT !.age = @ + 1] : m \in c \ dl}

Tick ==
  /\ now < MaxT /\ now' = now + 1
  /\ \E ia, ib \in {0, 1, 2} :
       /\ clk' = [clk EXCEPT !["A"] = @ + ia, !["B"] = @ + ib]
       /\ \A h \in {"A", "B"} : clk'[h] - now' <= Dr /\ now' - clk'[h] <= Dr
  /\ \E dab \in SUBSET cab, dba \in SUBSET cba,
        opn \in {k \in Ks : st[k] = "none" /\ \A j \in Ks : j < k => st[j] # "none"} \cup {0},
        step \in Ks \cup {0}, imp \in BOOLEAN :
     /\ Arrive(cab, dab) /\ Arrive(cba, dba)
     /\ LET cA == clk'["A"]
            cB == clk'["B"]
            reqs  == {m.k : m \in {x \in dba : x.t = "req"}}
            dones == {m.k : m \in {x \in dba : x.t = "done"}}
            (* A: answers every request it receives, from its own state *)
            ans2  == [k \in Ks |-> IF k \in reqs /\ ~aImp THEN cA ELSE ans[k]]
            hold2 == [k \in Ks |-> IF k \in dones THEN FALSE
                                   ELSE IF k \in reqs /\ ~aImp THEN TRUE
                                   ELSE hold[k] /\ cA < ans2[k] + Hold]
            free  == \A k \in Ks : ~hold2[k]
            aImp2 == aImp \/ (imp /\ free)
            replies == {[k |-> k, held |-> aImp, age |-> 0] : k \in reqs}
            (* B: answers that arrived, each naming its request          *)
            nh    == {m.k : m \in {x \in dab : ~x.held}}
            got2  == [k \in Ks |-> IF k \in nh /\ st[k] = "open" THEN cB ELSE got[k]]
            first2 == [k \in Ks |-> IF k = opn THEN cB
                                   ELSE IF RetryNewWindow /\ st[k] = "open" THEN cB
                                   ELSE first[k]]
            Base(k) == IF WinFromAnswer THEN got2[k] ELSE first2[k]
            Usable(k) == /\ st[k] = "open"
                         /\ (got2[k] >= 0 \/ (AnyAnswer /\ \E j \in Ks : got2[j] >= 0))
                         /\ cB <= Base(k) + R
            stepped == step # 0 /\ Usable(step)
            st2 == [k \in Ks |-> CASE k = opn -> "open"
                                   [] stepped /\ k = step -> "done"
                                   [] st[k] = "open" /\ ~stepped
                                      /\ cB > (IF WinFromAnswer /\ got2[k] >= 0 THEN got2[k] ELSE first2[k]) + R
                                      -> "abandoned"
                                   [] OTHER -> st[k]]
            sendsB == {[t |-> "req", k |-> k, age |-> 0] : k \in {j \in Ks : st2[j] = "open"}}
                      \cup {[t |-> "done", k |-> k, age |-> 0] :
                              k \in {j \in Ks : st2[j] \in {"done", "abandoned"} /\ st[j] # st2[j]}}
        IN
        /\ ans' = ans2 /\ hold' = hold2 /\ aImp' = aImp2
        /\ got' = got2 /\ first' = first2 /\ st' = st2
        /\ bSteps' = bSteps + (IF stepped THEN 1 ELSE 0)
        /\ bad' = (bad \/ (stepped /\ aImp2))
        /\ cab' = Age(cab, dab) \cup (IF lab THEN replies ELSE {})
        /\ cba' = Age(cba, dba) \cup (IF lba THEN sendsB ELSE {})
  /\ UNCHANGED <<lab, lba>>

Next == Tick \/ Cut \/ Heal
Spec == Init /\ [][Next]_vars

(* The claim: B never acts on "not held" once A holds the pool.           *)
ActsOnTruth == ~bad
(* Witness: B does act on an answer (the check is not vacuous).           *)
NoStep == bSteps = 0
=============================================================================
