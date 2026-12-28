module

public import Proofs.BeeKEM.Security.SelectLevelsFocusDomination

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

namespace Spot

open Attention (eligible serves noEdit)
open Replay.Nearby (Deck Near)
open Cost (Tick ViewBound)

open Attention (Law Focus Diffuse remaining Slowly)
open Finset

variable {W : Law m} {d : Target.Selectors m q} {G : Grouping m q} {p r : PublicEvent m}
    {u : Test m q} {F : Score m} {R : Nat → Nat}

noncomputable def distance (d : Target.Selectors m q) (p r : PublicEvent m)
    (G : Grouping m q) (F : Score m) : Amount :=
  fun z k ↦ ∑ j, |component d p G F z k j - component d r G F z k j|

def Agrees (d : Target.Selectors m q) (p r : PublicEvent m) (G : Grouping m q) (F : Score m) :=
  WindowSmall q (distance d p r G F)

theorem Agrees.iff_small (ok : Agrees d p r G F) :
    WindowSmall q (variation d p G F) ↔ WindowSmall q (variation d r G F) := by
  apply WindowSmall.iff_of_error ok
  intro z k _ _
  rw [variation,variation,← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ ↦ abs_abs_sub_abs_le_abs_sub ..)

abbrev Coefficients (G : Grouping m q) := ∀ z, Nat → Fin (G.size z) → ℝ

noncomputable def weighted (d : Target.Selectors m q) (p : PublicEvent m)
    (G : Grouping m q) (F : Score m) (c : Coefficients G) : Amount :=
  fun z k ↦ ∑ j, c z k j * component d p G F z k j

theorem Agrees.uniform (ok : Agrees d p r G F) :
    ∃ ε, Negligible ε ∧ ∀ c : Coefficients G, (∀ z k j, |c z k j| ≤ 1) →
      ∀ z k, 1 ≤ k → k ≤ q z+2 →
        ENNReal.ofReal |weighted d p G F c z k - weighted d r G F c z k| ≤ ε z := by
  obtain ⟨ε,small,le⟩ := ok
  refine ⟨ε,small,fun c bound z k pos hk ↦ le_trans ?_ (le z k pos hk)⟩
  apply ENNReal.ofReal_le_ofReal
  rw [weighted,weighted,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (le_abs_self _))
  refine sum_le_sum fun j _ ↦ ?_
  rw [← mul_sub,abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (bound z k j)

theorem variation_of_mass (dom : ∀ z k, Dominated (F z k) (W z k))
    (small : UniformSmall (Attention.mass q W p)) (d : Target.Selectors m q) (G : Grouping m q) :
    WindowSmall q (variation d p G F) :=
  (window_iff q _).mp (small.mono fun z k _ ↦ (dom z _).bound _ (label d G z (clipped q z k)))

end Spot

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
