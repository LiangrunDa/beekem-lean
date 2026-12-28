module

public import Proofs.BeeKEM.Security.SelectLevelsShareClasses

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (clipped clipped_le clipped_pos)
open Varying (height poly_height)

namespace Share

open Attention Concentration
open History (Tables Label region)

open Finset

variable {I X : Type} [Fintype I] {n : Nat} {μ : Weights X} {F : (X → Prop) → ℝ}
    {u v : X → Prop}

noncomputable def variation (F : (X → Prop) → ℝ) (p : X → Prop) (f : X → I) :=
  ∑ i, |F (fun t ↦ p t ∧ f t = i)|

theorem nonneg (F : (X → Prop) → ℝ) (p : X → Prop) (f : X → I) :
    0 ≤ variation F p f := sum_nonneg fun _ _ ↦ abs_nonneg _

theorem merge (ok : Spot.Additive F) (p : X → Prop) (f : X → I) (g : X → Fin n)
    (back : Fin n → I) (agree : ∀ x, p x → f x = back (g x)) :
    variation F p f ≤ variation F p g := by
  classical
  unfold variation
  rw [← sum_fiberwise univ back (fun j ↦ |F (fun t ↦ p t ∧ g t = j)|)]
  refine sum_le_sum fun i _ ↦ ?_
  have eq : (fun t ↦ p t ∧ f t = i) =
      fun t ↦ p t ∧ g t ∈ univ.filter (fun j ↦ back j = i) := by
    funext t
    simp only [mem_filter,mem_univ,true_and]
    exact propext (and_congr_right fun yes ↦ by rw [agree t yes])
  rw [eq,ok.cells]
  exact abs_sum_le_sum_abs _ _

theorem bounded (ok : Spot.Dominated F μ) (p : X → Prop) (f : X → I) :
    ENNReal.ofReal |variation F p f| ≤ μ.value p := by
  rw [abs_of_nonneg (nonneg ..),variation,ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ abs_nonneg _)]
  exact (sum_le_sum (s := univ) (g := μ.partMass p f) fun _ _ ↦ ok.2 _).trans_eq
    ((μ.sum_partMass p f univ).trans (by simp))

theorem combine (ok : Spot.Additive F) (f : X → I) (dis : ∀ t, v t → ¬ u t) :
    variation F (fun t ↦ u t ∨ v t) f ≤ variation F u f + variation F v f := by
  unfold variation
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ ↦ ?_
  simp only [or_and_right]
  rw [ok.2 (fun t ↦ u t ∧ f t = i) (fun t ↦ v t ∧ f t = i) (fun t h g ↦ dis t h.1 g.1)]
  exact abs_add_le _ _

end Share

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
