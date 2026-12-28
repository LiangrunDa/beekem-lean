module

public import Proofs.BeeKEM.Security.LotteryMeasure
public import Proofs.BeeKEM.Security.ResidualScore

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Lottery

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h k L d M : Nat}

structure Design (m q k L M : Nat) where
  ok : Residual.Rule m
  choose : Slot q → Transcript (User m) → Fin L → Bool
  mask : Slot q → Fin L → Mask m q
  active : ∀ i r, (mask i r).row i = true
  count : ∀ i t, Screen.Accept k i.val t → ok t = true →
    (Finset.univ.filter fun r ↦ choose i t r).card = M

variable (J : Design m q k L M)

def base (m q : Nat) : Plan m q 1 :=
  Plan.single (fun _ ↦ ⟨fun _ ↦ true, fun _ ↦ true⟩) (fun _ ↦ rfl)

def plan (r : Fin L) : Plan m q 2 where
  part i t := if J.ok t && J.choose i t r then 1 else 0
  mask i _ := J.mask i r
  active i _ := J.active i r

theorem marked (i : Slot q) (r : Fin L) (t : Transcript (User m)) :
    accept (plan J r).part k i 1 t ↔
      (Screen.Accept k i.val t ∧ J.ok t = true) ∧ J.choose i t r = true := by
  cases ht : J.ok t <;> cases hc : J.choose i t r <;> simp [accept, plan, ht, hc]

theorem base_iff (i : Slot q) (t : Transcript (User m)) :
    accept (Residual.splitPlan (base m q) J.ok).part k i (0 : Fin 1).succ t ↔
      Screen.Accept k i.val t ∧ J.ok t = true := by
  rw [Residual.succ]
  simp [accept, base, Plan.single]

variable {Ω : Type} (D : Data (User m) Ω P n) (f : Transform Ω n)
    (B : Ω → Player P n m) [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem slice_sum (i : Slot q) (b : Bool) :
    ∑ r, slice D f B k μ (plan J r).part i 1 b =
      M * slice D f B k μ (Residual.splitPlan (base m q) J.ok).part i (0 : Fin 1).succ b := by
  let run := fun ω : Coins Ω (Bits n) ↦ (D.derivedView f B k ω.1).eval
    (ReadTree.cut (if b then i.val else i.val+1) ω.2)
  refine measure_sum _ _ _ (fun ω ↦ J.choose i (run ω))
    (Position.stage_past _ _ _).measurableSet
    (fun _ ↦ (Position.stage_past _ _ _).measurableSet) ?_ ?_
  · intro ω h
    obtain ⟨sc,ok⟩ := (base_iff J i (run ω)).mp h
    exact J.count _ _ sc ok
  · intro ω r
    exact (marked J i r (run ω)).trans (and_congr_left' (base_iff J i (run ω)).symm)

theorem weighted (queries : ∀ x, Game.QueryBound (B x) (q+1)) :
    (M : ℝ) * (diff (fun b ↦ (law μ (uniform n)).real (D.derivedEvent f B k b)) -
      diff (Residual.rate J.ok D f B k μ)) =
      ∑ i : Slot q, ∑ r, diff (slice D f B k μ (plan J r).part i 1) := by
  rw [Residual.sum (base m q) J.ok D f B k μ queries, add_sub_cancel_left,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Fin.sum_univ_one, diff, Finset.sum_sub_distrib, slice_sum, mul_sub]

end Proofs.BeeKEM.Security.Live.Wide.Select.Lottery
