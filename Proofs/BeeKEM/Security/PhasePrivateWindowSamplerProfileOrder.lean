module

public import Mathlib.Data.Fin.Tuple.Sort
public import Proofs.BeeKEM.Security.PhasePrivateWindowSamplerProfileShiftMain

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Private.Window

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Meter (Actor)
open Oracle
open Learning Learning.BatchFit Learning.BatchFit.Prune
open Sampling (Setup)
open Learning.BatchFit.Prune.Filtered.VCD.Input
open Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Meter
  (seeds steps plainTrace derivedTrace mode)

variable {P : Nat → Suite} {bits m q h r s L W N : Nat → Nat} {σ : Nat → Type}
open Pack (Feature Online)
open Cost (Tick)
open Lottery.Retry (mean mean_const)
open Residual (Amount magnitude)
open RandomBits (clipped)

open Pack.Meter (Routine)

namespace Sampler

namespace Profile

open Lottery.Retry (hits misses failed)
open Finset
open Tally (yes portion margin distance)
open scoped ENNReal

variable {w n d e : Nat}

variable {α : Type} [Fintype α]

namespace Shift

namespace Matching

variable (P Q : α → Nat)

noncomputable def order : Fin (Fintype.card α) ≃ α :=
  let e := (Fintype.equivFin α).symm
  (Tuple.sort (P ∘ e)).trans e

theorem monotone : Monotone (P ∘ order P) :=
  Tuple.monotone_sort (P ∘ (Fintype.equivFin α).symm)

theorem rank (i : Fin (Fintype.card α)) (t : Nat) :
    i.val < (yes (below P t)).card ↔ P (order P i) ≤ t := by
  have card : (yes (below P t)).card =
      (univ.filter fun j ↦ (P ∘ order P) j ≤ t).card := by
    apply card_bij' (fun u _ ↦ (order P).symm u) (fun j _ ↦ order P j)
    · intro u hu
      simpa [yes,below] using hu
    · intro j hj
      simpa [yes,below] using hj
    · exact fun _ _ ↦ Equiv.apply_symm_apply _ _
    exact fun _ _ ↦ Equiv.symm_apply_apply _ _
  rw [card]
  exact Tuple.lt_card_le_iff_apply_le_of_monotone (monotone P)

def moveBack (n b : Nat) : Equiv.Perm (Fin n) :=
  if h : b < n then
    let _ : NeZero n := ⟨(Nat.zero_le b |>.trans_lt h).ne'⟩
    Equiv.subRight ⟨b,h⟩
  else Equiv.refl _

theorem position (i : Fin n) {b : Nat} (h : b ≤ i.val) :
    (moveBack n b i).val = i.val - b := by
  have lt := h.trans_lt i.isLt
  let _ : NeZero n := ⟨(Nat.zero_le b |>.trans_lt lt).ne'⟩
  simp only [moveBack,dite_eq_left lt,Equiv.subRight_apply]
  exact Fin.sub_val_of_le (a := i) (b := ⟨b,lt⟩) h

noncomputable def pair (b : Nat) : Equiv.Perm α :=
  (order P).symm.trans ((moveBack (Fintype.card α) b).trans (order Q))

noncomputable def skipped (b : Nat) : Finset α := univ.filter fun u ↦ ((order P).symm u).val < b

theorem few (b : Nat) : (skipped P b).card ≤ b := by
  conv_rhs => rw [← card_range b]
  apply card_le_card_of_injOn (fun u ↦ ((order P).symm u).val)
  · exact fun _ hu ↦ mem_range.mpr (mem_filter.mp hu).2
  exact fun _ _ _ _ eq ↦ (order P).symm.injective (Fin.ext eq)

end Matching

end Shift

end Profile

end Sampler

end Proofs.BeeKEM.Security.Live.Phase.Private.Window
