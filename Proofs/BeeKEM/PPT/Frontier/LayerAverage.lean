module

public import Proofs.BeeKEM.PPT.Frontier.LayerSheet

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select
open Live.Wide.Select.Levels (Groups Trials Profile)
open Live.Wide.Select.Levels.Meter (Place source)
open Live.Wide.Select.Levels.Meter
open AllowedTargets (combine)
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Oracle
open scoped ENNReal

namespace Layers

open Lottery.Retry (mean)

variable {t q L h : Nat}

def rows (t q L : Nat) := t * ((q+1)*L)

def splitRow : Fin (rows t q L) ≃ Fin t × Wide.Slot q × Fin L :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv.symm)

def direction (i j : Wide.Slot q) (b : Bool) := if j.val ≤ i.val then b else false

theorem pad_sum (i : Wide.Slot q) (f : Wide.Slot q → Bool → ℝ) :
    (∑ a : Fin (i.val+1), diff (f (Fin.castLE i.isLt a))) =
      ∑ j : Wide.Slot q, diff (fun b ↦ f j (direction i j b)) := by
  classical
  let s := Finset.univ.filter (fun j : Wide.Slot q ↦ j.val ≤ i.val)
  refine Eq.trans (b := ∑ j ∈ s, diff (f j)) ?_ ?_
  · refine Finset.sum_bij (fun a _ ↦ Fin.castLE i.isLt a) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro a _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Nat.le_of_lt_succ a.isLt⟩
    · intro a _ b _ e
      exact Fin.ext (congrArg (@Fin.val (q+1)) e)
    · intro j hj
      exact ⟨⟨j.val,Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2⟩,Finset.mem_univ _,rfl⟩
  · unfold s
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases lt : j.val ≤ i.val <;> simp [diff,direction,lt]

theorem rectangle (f : Fin t → Wide.Slot q → Fin L → Wide.Slot q → Bool → ℝ) :
    (∑ a, ∑ i, ∑ r, ∑ j : Fin (i.val+1), diff (f a i r (Fin.castLE i.isLt j))) =
      ∑ x : Fin (rows t q L), ∑ j : Wide.Slot q, diff (fun b ↦
        let (a,i,r) := splitRow x
        f a i r j (direction i j b)) := by
  rw [← Equiv.sum_comp (splitRow (t := t) (q := q) (L := L)).symm,Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Equiv.apply_symm_apply, pad_sum]

def loss (q L h : Nat) := 2 * ((q+1)*L*(q+1)) * h

theorem average (pos : 0 < t) (f : Fin t → Wide.Slot q → Fin L → Wide.Slot q → Bool → ℝ)
    (gap : ℝ)
    (eq : (∑ x : Fin (rows t q L), ∑ j : Wide.Slot q, diff (fun b ↦
        let (a,i,r) := splitRow x
        f a i r j (direction i j b))) =
      2 * ((rows t q L * (q+1) : Nat) : ℝ) * h * gap) :
    (mean fun a ↦ ∑ i, ∑ r, ∑ j : Fin (i.val+1), diff (f a i r (Fin.castLE i.isLt j))) =
      (loss q L h : ℝ) * gap := by
  rw [mean, rectangle, eq, div_eq_iff (Nat.cast_ne_zero.mpr pos.ne')]
  unfold rows loss
  push_cast
  ring

end Layers

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
