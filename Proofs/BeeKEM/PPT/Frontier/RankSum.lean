module

public import Proofs.BeeKEM.PPT.Frontier.MovingFinal

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Groups

open MeasureTheory IdealSecret SingleChallenge Batch.Path

variable {P : Suite} {n m q h : Nat}
    [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
    [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]

theorem sum_miss (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (f : Transform (Draw P m q h) n) (k : Nat) (A : Derived.Tagged P n m q)
    (S : Sources P Unit) (p : Transcript (User m) → Prop)
    (limit : ∀ tags, Game.QueryBound (A tags) (q+1)) :
    (∑ i : Slot q, diff (publicMiss hh K e f k A i S p)) =
      diff (originalRate hh K e f k A S (fun _ t ↦ Game.Accept k true t ∧ ¬ p t)) := by
  classical
  let D := generate m q h hh K e
  let B := fun x : Draw P m q h ↦ A (Derived.tags x)
  let ok : Residual.Rule m := fun t ↦ decide (p t)
  let F := Lottery.base m q
  let μ := draws S m q h
  have eq (t) : ok t = false ↔ ¬ p t := decide_eq_false_iff_not
  refine Eq.trans ?_ ((Residual.zero_sum F ok D f B k μ (fun _ ↦ limit _)).symm.trans ?_)
  · refine Finset.sum_congr rfl fun i _ ↦ congrArg diff (funext fun b ↦ ?_)
    refine congrArg (law μ (uniform n)).real ?_
    ext w
    change (Screen.Accept k i.val (outcome hh K e f k A i b w) ∧ ¬ p _) ↔
      accept (Residual.splitPlan F ok).part k i 0 (outcome hh K e f k A i b w)
    rw [Residual.zero,eq]
  · refine congrArg diff (funext fun b ↦ congrArg (law μ (uniform n)).real ?_)
    ext w
    simp only [Residual.event,Residual.outside,Endpoint.actual,Set.mem_ofPred_eq,eq]
    rfl

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Groups
