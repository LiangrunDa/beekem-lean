module

public import Proofs.BeeKEM.Security.SelectLevelsSpotCancel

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

open Finset

variable {X : Type} {n : Nat} {F : (X → Prop) → ℝ}

def Additive (F : (X → Prop) → ℝ) : Prop :=
  F (fun _ ↦ False) = 0 ∧ ∀ p r, (∀ t, r t → ¬p t) →
    F (fun t ↦ p t ∨ r t) = F p + F r

variable (p : X → Prop) (part : X → Fin n)

theorem Additive.cells (add : Additive F) (J : Finset (Fin n)) :
    F (fun t ↦ p t ∧ part t ∈ J) = ∑ j ∈ J, F (fun t ↦ p t ∧ part t = j) := by
  induction J using Finset.induction_on with
  | empty => simpa only [notMem_empty,and_false,sum_empty] using add.1
  | @insert j J no ih =>
    have split : (fun t ↦ p t ∧ part t ∈ insert j J) =
        fun t ↦ (p t ∧ part t = j) ∨ (p t ∧ part t ∈ J) := by
      funext t
      simp only [mem_insert,and_or_left]
    rw [split,add.2 (fun t ↦ p t ∧ part t = j) (fun t ↦ p t ∧ part t ∈ J)
      (fun _ h g ↦ no (g.2 ▸ h.2)),ih,sum_insert no]

theorem Additive.pool (add : Additive F) (f : Fin n → Bool) (b : Bool) :
    F (fun t ↦ p t ∧ f (part t) = b) =
      ∑ j, if f j = b then F (fun t ↦ p t ∧ part t = j) else 0 := by
  simpa only [mem_filter,mem_univ,true_and,sum_filter] using
    add.cells p part (univ.filter (fun j ↦ f j = b))

noncomputable def sign (g : Fin n → ℝ) (j : Fin n) : Bool := decide (0 ≤ g j)

theorem sign_sum (g : Fin n → ℝ) :
    ∑ j, |g j| = (∑ j, if sign g j = true then g j else 0) -
      ∑ j, if sign g j = false then g j else 0 := by
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  by_cases pos : 0 ≤ g j
  · simp [sign,pos,abs_of_nonneg pos]
  simp [sign,pos,abs_of_neg (not_le.mp pos)]

theorem Additive.variation (add : Additive F) :
    let g := fun j ↦ F (fun t ↦ p t ∧ part t = j)
    ∑ j, |g j| = F (fun t ↦ p t ∧ sign g (part t) = true) -
      F (fun t ↦ p t ∧ sign g (part t) = false) := by
  intro g
  rw [add.pool p part,add.pool p part]
  exact sign_sum g

end Spot

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
