module

public import Proofs.BeeKEM.Security.CommonMassStrong

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Mass

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h k L M : Nat}

variable {Ω : Type} [MeasurableSpace Ω]
    (ok p : Residual.Rule m) (D : Data (User m) Ω P n) (f : Transform Ω n)
    (B : Ω → Player P n m) (k : Nat) (μ : Measure Ω)

def Hit (t : Transcript (User m)) : Prop :=
  (t.guess = true ∧ p t = true) ∧ ok t = true

noncomputable def hit (b : Bool) : ℝ :=
  (law μ (uniform n)).real (event D f (fun x ↦ track (B x)) k (Hit ok p) b)

noncomputable def miss (b : Bool) : ℝ :=
  (law μ (uniform n)).real
    (event D f B k (fun t ↦ p (positive t) = true ∧ ok (positive t) = false) b)

noncomputable def active (b : Bool) : ℝ :=
  (law μ (uniform n)).real (event D f B k (fun t ↦ p (positive t) = true) b)

noncomputable def penalty : ℝ :=
  miss ok p D f B k μ false + max 0 (diff (active p D f B k μ))

theorem nonneg : 0 ≤ penalty ok p D f B k μ :=
  add_nonneg measureReal_nonneg (le_max_left ..)

theorem penalty_all :
    penalty ok (any m) D f B k μ = miss ok (any m) D f B k μ false := by
  have eq (b : Bool) :
      event D f B k (fun t ↦ any m (positive t) = true) b = Set.univ := by
    ext w; simp [event, any]
  simp only [penalty, diff, active, eq, sub_self, max_self, add_zero]

variable [Countable Ω] [MeasurableSingletonClass Ω] [IsProbabilityMeasure μ]

theorem partition (b : Bool) :
    miss ok p D f B k μ b + hit ok p D f B k μ b = active p D f B k μ b := by
  let U := event D f B k (fun t ↦ p (positive t) = true ∧ ok (positive t) = false) b
  let V := event D f (fun x ↦ track (B x)) k (Hit ok p) b
  have disj : Disjoint U V := by
    refine Set.disjoint_left.mpr ?_
    intro w hu hv
    simp only [U, V, event, Set.mem_ofPred_eq, visible, Hit] at hu hv
    exact Bool.false_ne_true (hu.2.symm.trans hv.2)
  have union : U ∪ V = event D f B k (fun t ↦ p (positive t) = true) b := by
    ext w
    simp only [Set.mem_union, U, V, event, Set.mem_ofPred_eq, visible, Hit]
    generalize Public.visible ((D.derived f).game.run (B w.1) k (fun _ ↦ b) w) = t
    cases e : ok (positive t) <;> simp [show (positive t).guess = true by rfl]
  exact (measureReal_union disj (measurable _ _ _ _ _ _)).symm.trans (congrArg _ union)

omit [Countable Ω] [MeasurableSingletonClass Ω] in
theorem rate_le (permitted : Admits p k) (b : Bool) :
    Residual.rate ok D f B k μ b ≤ miss ok p D f B k μ b := by
  refine measureReal_mono ?_
  intro w hw
  let t := Public.visible ((D.derived f).game.run (B w.1) k (fun _ ↦ b) w)
  change Game.Accept k true t ∧ ok t = false at hw
  change p (positive t) = true ∧ ok (positive t) = false
  have eq : positive t = t := by
    have yes : t.guess = true := hw.1.2
    rw [positive, ← yes]
  rw [eq]
  exact ⟨permitted _ hw.1,hw.2⟩

theorem transfer (permitted : Admits p k) :
    |diff (Residual.rate ok D f B k μ)| ≤ penalty ok p D f B k μ +
      |diff (hit ok p D f B k μ)| := by
  refine (Residual.rate_bound ok D f B k μ).trans (max_le ?_ ?_)
  · refine (rate_le ok p D f B k μ permitted true).trans ?_
    have active_le := le_max_right (0 : ℝ) (diff (active p D f B k μ))
    have hit_le := neg_le_abs (diff (hit ok p D f B k μ))
    unfold penalty
    unfold diff at *
    linarith only [partition ok p D f B k μ true, partition ok p D f B k μ false, active_le, hit_le]
  · exact (rate_le ok p D f B k μ permitted false).trans
      ((le_add_of_nonneg_right (le_max_left ..)).trans (le_add_of_nonneg_right (abs_nonneg _)))

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Mass
