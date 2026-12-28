module

public import Proofs.BeeKEM.PPT.Frontier.RankScan
public import Proofs.BeeKEM.PPT.Frontier.RankPrice

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select
open Live.Wide.Select.Levels
open Levels.Online
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open IdealSecret (Bits)
open Lottery.AddressSampler (rank)

namespace Ranking

variable {M Q h k n : Nat} {A : Type} {enc : A ↪ Word}

open Phase.Learning Agreement ClientView

private theorem replay_bound {M Q : Nat} (v : Observe.State (User M))
    (rs : List (Request (User M)))
    (ok : Kept unitWire 0 v.log.length (unitBound M) v.s)
    (le : (Observe.run v rs).value.log.length ≤ Q+1) :
    DagBound Q (Observe.run v rs).value.dag := by
  induction rs generalizing v with
  | nil => exact ok.dag le
  | cons req rs ih =>
    refine ih (Observe.step v req).value ?_ le
    rw [Observe.step_log, List.length_append, List.length_singleton]
    exact ok.syntax_step req

theorem dag_bound {hh : 0 < h} {x : Transcript (User M)} (run : Replay.RealLog Q hh k x) :
    DagBound Q x.dag := by
  cases run with
  | mk K e f x y w B lim _ _ =>
    have seen := Observe.observes (generate M Q h hh K e) f k (x,y) w B
    simp only [Public.visible]
    rw [← seen.2]
    apply replay_bound _ _ .empty
    rw [seen.1]
    exact lim.length _ k w (x,y)

def check (M Q h k i d : Nat) (tr : Word) : Bool :=
  affordable (countA M Q h k i tr) (countB M Q h k i tr)
    (countC M Q h k i tr) (countE M Q h k i tr) d

theorem check_value {hh : 0 < h} {i : Wide.Slot Q} {x : Transcript (User M)}
    (d : Nat) (run : Replay.RealLog Q hh k x) (hit : Screen.Accept k i.val x) :
    check M Q h k i.val d (reportCode Q x) = true ↔ Cuts.price hh k i x ≤ d := by
  have dg := dag_bound run
  rw [check,affordable_iff,countA_value hh k i x dg run hit,countB_value hh k i x dg run hit,
    countC_value hh k i x dg run hit,countE_value hh k i x dg run hit]
  rfl

@[fun_prop] theorem check_time {M Q h k i d : A → Nat} {tr : A → Word}
    (hm : ComputableInPolyTime M enc encUnary) (hq : ComputableInPolyTime Q enc encUnary)
    (hh : ComputableInPolyTime h enc encUnary) (hk : ComputableInPolyTime k enc encUnary)
    (hi : ComputableInPolyTime i enc encUnary) (hd : ComputableInPolyTime d enc encUnary)
    (ht : ComputableInPolyTime tr enc encBits) :
    ComputableInPolyTime (fun y ↦ check (M y) (Q y) (h y) (k y) (i y) (d y) (tr y))
      enc encBool :=
  affordable_time (countA_time hm hq hh hk hi ht) (countB_time hm hq hh hk hi ht)
    (countC_time hm hq hh hk hi ht) (countE_time hm hq hh hk hi ht) hd

end Ranking

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
