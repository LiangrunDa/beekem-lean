module

public import Proofs.BeeKEM.Security.WavePoolBound

@[expose] public section

namespace Proofs.BeeKEM.Security.Wave

open MeasureTheory Batch.Pool Batch.Path IdealSecret
open _root_.Proofs.BeeKEM.Security.Batch

abbrev PublicProgram (P : Suite) (n : Nat) (X : Type) :=
  Root.Output P n → X → Bool

abbrev Side (P : Suite) (W : Type) (h N : Nat) := Nat × Pool.Sim P W h N

variable {P : Suite} {W X : Type} {n h N Q : Nat}
    (D : Cells P W n h N Q)

def publicProgram : PublicProgram P n (Side P W h N) :=
  fun y x ↦ runPublic D (x.1, y, x.2)

variable [MeasurableSpace W] [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
    (S : Path.Sources P W)

noncomputable def publicSide (h N Q : Nat) : Measure (Side P W h N) :=
  (Position.draw Q).prod (simulation S h N)

instance (h N Q : Nat) : IsProbabilityMeasure (publicSide S h N Q) := by
  unfold publicSide
  infer_instance

noncomputable def outputGame [MeasurableSpace X] (ρ : Measure (Root.Origin P))
    (e : P.SK ↪ Bits n) (μ : Measure X) (A : PublicProgram P n X) (b : Bool) : ℝ :=
  ((Root.outputLaw ρ e b).prod μ).real {x | A x.1 x.2 = true}

omit [MeasurableSpace P.DK] [MeasurableSpace P.Coins] in
theorem outputGame_le [MeasurableSpace X] {ρ : Measure (Root.Origin P)}
    {e : P.SK ↪ Bits n} (μ : Measure X) [IsProbabilityMeasure μ] (A : PublicProgram P n X)
    (meas : MeasurableSet {x : Root.Output P n × X | A x.1 x.2 = true})
    {Ξ : Type} [MeasurableSpace Ξ] {γ : Measure Ξ} [IsProbabilityMeasure γ]
    {f g : Ξ → Root.Output P n}
    (hf : MeasurePreserving f γ (Root.outputLaw ρ e true))
    (hg : MeasurePreserving g γ (Root.outputLaw ρ e false)) :
    |diff (outputGame ρ e μ A)| ≤ γ.real {x | f x ≠ g x} := by
  let event := {x | f x ≠ g x} ×ˢ (Set.univ : Set X)
  have mass : (γ.prod μ).real event = γ.real {x | f x ≠ g x} := by
    simp [event, measureReal_def]
  rw [← mass]
  apply ReplayCoupling.measureReal_gap_le (hf.prod (MeasurePreserving.id μ))
    (hg.prod (MeasurePreserving.id μ)) meas meas
  refine ae_of_all _ fun x outside ↦ ?_
  have eq : f x.1 = g x.1 := by
    by_contra ne
    exact outside ⟨ne, trivial⟩
  change A (f x.1) x.2 = true ↔ A (g x.1) x.2 = true
  rw [eq]

variable [Countable W] [MeasurableSingletonClass W] [Countable P.PK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]
    {e : P.SK ↪ Bits n}

theorem outputGame_eq (same : ∀ i, (D i i true).encode = e) :
    outputGame S.root e (publicSide S h N Q) (publicProgram D) = testOut D S := by
  funext b
  let law := Root.outputLaw S.root e b
  have : IsProbabilityMeasure law := by unfold law Root.outputLaw; infer_instance
  have swap := (measurePreserving_prodAssoc (Position.draw Q) law (simulation S h N)).comp
    ((Measure.measurePreserving_swap.prod
      (MeasurePreserving.id (simulation S h N))).comp
      ((measurePreserving_prodAssoc law (Position.draw Q) (simulation S h N)).symm _))
  let E := {x | runPublic D x = true}
  exact (swap.measureReal_preimage (Set.to_countable E).measurableSet.nullMeasurableSet).trans
    (testPublic_law D S same b)

theorem output_le (same : ∀ i, (D i i true).encode = e)
    {Ξ : Type} [MeasurableSpace Ξ] {γ : Measure Ξ} [IsProbabilityMeasure γ]
    {f g : Ξ → Root.Output P n}
    (hf : MeasurePreserving f γ (Root.outputLaw S.root e true))
    (hg : MeasurePreserving g γ (Root.outputLaw S.root e false)) :
    |diff (testOut D S)| ≤ γ.real {x | f x ≠ g x} := by
  rw [← outputGame_eq D S same]
  exact outputGame_le _ _ (Set.to_countable _).measurableSet hf hg

theorem bound_with_output [Countable P.SK] [MeasurableSingletonClass P.SK]
    (p : Fin Q → Nat → Bool → ℝ) (step : ∀ i j, j < i → ∀ b,
      p i j.val b = (D i j b).prob S 0 true ∧ p i (j.val+1) b = (D i j b).prob S h true)
    (last : ∀ i b, p i i.val b = (D i i true).prob S 0 b)
    (same : ∀ i, (D i i true).encode = e)
    {Ξ : Type} [MeasurableSpace Ξ] {γ : Measure Ξ} [IsProbabilityMeasure γ]
    {f g : Ξ → Root.Output P n}
    (hf : MeasurePreserving f γ (Root.outputLaw S.root e true))
    (hg : MeasurePreserving g γ (Root.outputLaw S.root e false)) :
    |∑ i, diff (p i 0)| ≤ 2 * (Q : ℝ)^2 * h * (|diff (testH D S)| + |diff (testE D S)|) +
      Q * γ.real {x | f x ≠ g x} :=
  (bound D S p step last).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (output_le D S same hf hg) (by positivity)))

end Proofs.BeeKEM.Security.Wave
