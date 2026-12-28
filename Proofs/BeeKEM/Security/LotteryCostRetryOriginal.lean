module

public import Proofs.BeeKEM.Security.LotteryCostRetryResult

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Retry.Compile

open MeasureTheory IdealSecret SingleChallenge Batch.Path

variable {Ω : Type} [MeasurableSpace Ω] {P : Suite} {n m q L w a r : Nat}
    (C : Menu m q w) (k : Nat) (D : Data (User m) Ω P n) (f : Transform Ω n)
    (B : Ω → Player P n m)

def visible (b : Bool) (x : Coins Ω (Bits n)) : Transcript (User m) :=
  Public.visible ((D.derived f).game.run (B x.1) k (fun _ ↦ b) x)

variable (μ : Measure Ω)

noncomputable def lowProb (a : Nat) (b : Bool) : ℝ :=
  (law μ (uniform n)).real {x | sparseEvent C k (visible k D f B b x) a}

noncomputable def margin (a : Nat) : ℝ :=
  max (lowProb C k D f B μ a true) (lowProb C k D f B μ a false)

noncomputable def extraProb (J : Menu m q L) (b : Bool) : ℝ :=
  (law μ (uniform n)).real {x | extra k (visible k D f B b x) J}

variable [Countable Ω] [MeasurableSingletonClass Ω]

theorem visible_measurable (b : Bool) (T : Transcript (User m) → Prop) :
    MeasurableSet {x | T (visible k D f B b x)} := by
  apply FreshTape.sections
  intro x
  exact ((D.derived f).measurable_run (B x) k (fun _ ↦ b)
    (fun t ↦ T (Public.visible t))).preimage (measurable_const.prodMk measurable_id)

variable [IsProbabilityMeasure μ]

theorem outside_eq (J : Menu m q L) (b : Bool) :
    Residual.rate (screen J k) D f B k μ b =
      Residual.rate (clear q k) D f B k μ b + extraProb k D f B μ J b := by
  let left := Residual.event (clear q k) D f B k b
  let right := {x | extra k (visible k D f B b x) J}
  have dis : Disjoint left right := Set.disjoint_left.mpr fun _ h u ↦
    Bool.false_ne_true (h.2.symm.trans u.1)
  unfold Residual.rate extraProb
  rw [← measureReal_union dis (visible_measurable k D f B b (fun t ↦ extra k t J))]
  exact congrArg (Measure.real _) (Set.ext fun x ↦ screen_split k J _)

variable (pos : 0 < a) (rep : 0 < r)

theorem mean_extra (b : Bool) :
    mean (fun s ↦ Residual.rate (screen (table C (Nat.mul_pos pos rep) s) k) D f B k μ b) =
      Residual.rate (clear q k) D f B k μ b +
      mean (fun s ↦ extraProb k D f B μ (table C (Nat.mul_pos pos rep) s) b) := by
  simp_rw [outside_eq k D f B μ]
  unfold mean
  rw [Finset.sum_add_distrib, add_div]
  exact congrArg (· + _) (mean_const (total C (a*r)) _)

theorem extra_le (b : Bool) :
    mean (fun s ↦ extraProb k D f B μ (table C (Nat.mul_pos pos rep) s) b) ≤
      lowProb C k D f B μ a b + delta q r :=
  sparse_bound (law μ (uniform n)) C k pos rep (visible k D f B b)
    (visible_measurable k D f B b (fun t ↦ sparseEvent C k t a))
    (fun _ ↦ visible_measurable k D f B b (fun t ↦ extra k t _))

theorem compare_rare :
    |mean (fun s ↦ diff (Residual.rate (screen (table C (Nat.mul_pos pos rep) s) k)
      D f B k μ)) - diff (Residual.rate (clear q k) D f B k μ)| ≤
        margin C k D f B μ a + delta q r := by
  let z := fun b ↦ mean (fun s ↦ extraProb k D f B μ (table C (Nat.mul_pos pos rep) s) b)
  have nn (b : Bool) : 0 ≤ z b := by
    apply div_nonneg _ (Nat.cast_nonneg _)
    exact Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg
  have left : z true ≤ margin C k D f B μ a + delta q r :=
    (extra_le C k D f B μ pos rep true).trans (add_le_add (le_max_left _ _) le_rfl)
  have right : z false ≤ margin C k D f B μ a + delta q r :=
    (extra_le C k D f B μ pos rep false).trans (add_le_add (le_max_right _ _) le_rfl)
  rw [mean_diff]
  simp only [diff, mean_extra C k D f B μ pos rep]
  change |_ + z true - (_ + z false) - _| ≤ _
  exact abs_le.mpr ⟨by linarith [nn true], by linarith [nn false]⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Retry.Compile
