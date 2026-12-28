module

public import Proofs.BeeKEM.Security.CommonPackRate
public import Proofs.BeeKEM.Security.CommonRouteSigned

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h k L M B : Nat}

open Finset

variable {Q : Nat}

def tail (D : Fin B → Fin Q → Bool → ℝ) (i : Fin B) (s : Nat) (b : Bool) :=
  ∑ j : Fin Q, if s ≤ j.val then D i j b else 0

theorem tail_step (D : Fin B → Fin Q → Bool → ℝ) (i : Fin B) (j : Fin Q) (b : Bool) :
    tail D i j.val b - tail D i (j.val+1) b = D i j b := by
  rw [tail,tail,← sum_sub_distrib, sum_eq_single j]
  · simp
  · intro r _ ne
    have no : j.val ≠ r.val := fun e ↦ ne (Fin.ext e.symm)
    simp only [show j.val ≤ r.val ↔ j.val+1 ≤ r.val by omega, sub_self]
  · simp

theorem tail_last (D : Fin B → Fin Q → Bool → ℝ) (i : Fin B) :
    diff (tail D i Q) = 0 := by
  have last (j : Fin Q) := Nat.not_le_of_lt j.isLt
  simp [diff,tail,last]

theorem switch_sum (p : Fin L → Nat → Bool → ℝ) (D : Fin B → Fin Q → Bool → ℝ)
    (step : ∀ j : Fin Q, ∀ b, ∑ r, (p r j.val b - p r (j.val+1) b) = ∑ i, D i j b)
    (last : ∀ r, diff (p r Q) = 0) :
    ∑ r, diff (p r 0) = ∑ i, diff (tail D i 0) := by
  have eq (r : Fin L) : diff (p r 0) =
      ∑ j : Fin Q, diff (fun b ↦ p r j.val b - p r (j.val+1) b) := by
    simpa only [last, sub_zero] using Route.telescope (p r)
      (fun j : Fin Q ↦ fun b ↦ p r j.val b - p r (j.val+1) b) (fun _ _ ↦ rfl)
  simp_rw [eq]
  simp only [tail,diff,Nat.zero_le,ite_true,← sum_sub_distrib]
  rw [sum_comm,sum_comm (s := (univ : Finset (Fin B)))]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [sum_sub_distrib,step j true,step j false,sum_sub_distrib]

variable {W : Type} [MeasurableSpace W] [Countable W] [MeasurableSingletonClass W]
variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]
variable {N : Nat} (S : Sources P W)
    (p : Fin L → Nat → Bool → ℝ) (root : S.root = (S.pairs.map Prod.fst).prod S.pairs)

include root

theorem raw_sum (D : Fin B → Raw.Cells P W n h N Q)
    (align : ∀ i j b, (D i j b).Aligned)
    (step : ∀ j : Fin Q, ∀ b, ∑ r, (p r j.val b - p r (j.val+1) b) =
      ∑ i, ((D i j b).prob S 0 - (D i j b).prob S h)) (last : ∀ r, diff (p r Q) = 0) :
    let E := AllowedTargets.combine D
    ∑ r, diff (p r 0) = 2 * (B : ℝ) * Q * h *
      (diff (Raw.testH E S) + diff (Raw.testE E S) + diff (Raw.testOut E S)) := by
  let d i j b := (D i j b).prob S 0 - (D i j b).prob S h
  exact (switch_sum p d step last).trans
    (Route.raw_signed D S (tail d) root align (tail_step d) (tail_last d))

theorem flex_sum (D : Fin B → Flex.Cells P W n h N Q)
    (step : ∀ j : Fin Q, ∀ b, ∑ r, (p r j.val b - p r (j.val+1) b) =
      ∑ i, ((D i j b).prob S 0 - (D i j b).prob S h)) (last : ∀ r, diff (p r Q) = 0) :
    let E := AllowedTargets.combine D
    ∑ r, diff (p r 0) = 2 * (B : ℝ) * Q * h *
      (diff (Flex.testH E S) + diff (Flex.testE E S)) := by
  let d i j b := (D i j b).prob S 0 - (D i j b).prob S h
  exact (switch_sum p d step last).trans
    (Route.flex_signed D S (tail d) root (tail_step d) (tail_last d))

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack
