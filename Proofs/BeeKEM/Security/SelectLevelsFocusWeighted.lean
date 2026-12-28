module

public import Proofs.BeeKEM.Security.SelectLevelsFocusPlayers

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

theorem agrees_iff : Agrees d p r G F ↔
    ∃ ε, Negligible ε ∧ ∀ c : Coefficients G, (∀ z k j, |c z k j| ≤ 1) →
      ∀ z k, 1 ≤ k → k ≤ q z+2 →
        ENNReal.ofReal |weighted d p G F c z k - weighted d r G F c z k| ≤ ε z := by
  refine ⟨Agrees.uniform,?_⟩
  rintro ⟨ε,small,all⟩
  let f := fun z k j ↦ component d p G F z k j - component d r G F z k j
  let c : Coefficients G := fun z k j ↦ if 0 ≤ f z k j then 1 else -1
  have bound : ∀ z k j, |c z k j| ≤ 1 := by
    intro z k j
    dsimp [c]
    split <;> simp
  refine ⟨ε,small,fun z k pos le ↦ ?_⟩
  have eq : distance d p r G F z k = weighted d p G F c z k - weighted d r G F c z k := by
    rw [distance,weighted,weighted,← sum_sub_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [← mul_sub]
    change |f z k j| = c z k j * f z k j
    by_cases yes : 0 ≤ f z k j
    · simp [c,yes,abs_of_nonneg yes]
    simp [c,yes,abs_of_neg (not_le.mp yes)]
  rw [eq]
  exact all c bound z k pos le

theorem Additive.total (add : ∀ z k, Additive (F z k)) (d : Target.Selectors m q)
    (p : PublicEvent m) (G : Grouping m q) (z k : Nat) :
    F z k (p z k) = ∑ j, component d p G F z k j := by
  simpa only [mem_univ,and_true,component] using (add z k).cells (p z k) (label d G z k) univ

theorem sum_small (add : ∀ z k, Additive (F z k))
    (small : WindowSmall q (variation d p G F)) :
    WindowSmall q (fun z k ↦ F z k (p z k)) := by
  obtain ⟨ε,tiny,le⟩ := small
  refine ⟨ε,tiny,fun z k pos hk ↦ le_trans ?_ (le z k pos hk)⟩
  change ENNReal.ofReal |F z k (p z k)| ≤ _
  rw [Additive.total add d p G]
  exact ENNReal.ofReal_le_ofReal ((abs_sum_le_sum_abs _ _).trans (le_abs_self _))

theorem reads_all (d : Target.Selectors m q) :
    Reads (always m q) d (fun _ _ _ ↦ True) :=
  fun _ _ _ _ _ _ ↦ iff_of_true rfl trivial

theorem portion_all (d : Target.Selectors m q) :
    portion d (fun _ _ _ ↦ True) = Attention.eligible d := by
  funext z k t
  exact and_true _

end Spot

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
