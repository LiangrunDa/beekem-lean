module

public import Proofs.BeeKEM.Security.PhasePrivateWindowCounting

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

namespace Counting

open Filtered

namespace Moment

variable {α : Nat → Type} [∀ z, Fintype (α z)]

abbrev Weight (α : Nat → Type) := ∀ z, Nat → α z → Option Nat

def pay (cap : Nat) : Option Nat → Nat
  | some u => min cap u
  | none => cap

def high (cap : Nat) : Option Nat → Bool
  | some u => decide (cap ≤ u)
  | none => true

theorem high_iff (n : Nat) (w : Option Nat) : high n w = true ↔ pay n w = n := by
  cases w <;> simp [high,pay]

variable (q : Nat → Nat) (U : Weight α)

def Bound (c : Nat) : Prop := ∀ i : Nat, ∃ l, ∀ z ≥ l, ∀ k, 1 ≤ k → k ≤ q z+2 →
  (∑ u : α z, pay (z^i) (U z k u)) ≤ z^c * Fintype.card (α z)

def Tail (c : Nat) : Prop := ∀ i : Nat, ∃ l, ∀ z ≥ l, ∀ k, 1 ≤ k → k ≤ q z+2 →
  z^i * (Tally.yes (fun u ↦ high (z^i) (U z k u))).card ≤ z^c * Fintype.card (α z)

theorem markov {β : Type} [Fintype β] {n : Nat}
    {p : β → Bool} {w : β → Option Nat} (le : ∀ u, p u = true → high n (w u) = true) :
    n * (Tally.yes p).card ≤ ∑ u : β, pay n (w u) := by
  calc
    _ = ∑ _u ∈ Tally.yes p, n := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ = ∑ u ∈ Tally.yes p, pay n (w u) := by
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      exact ((high_iff n (w u)).mp (le u (Finset.mem_filter.mp hu).2)).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

theorem tail {c : Nat} (h : Bound q U c) : Tail q U c := by
  intro i
  obtain ⟨l,le⟩ := h i
  exact ⟨l,fun z hz k hk up ↦ (markov (fun _ h ↦ h)).trans (le z hz k hk up)⟩

theorem at_precision {c : Nat} (h : Bound q U c) (i : Nat)
    (p : ∀ z, Nat → α z → Bool)
    (le : ∀ z k u, p z k u = true → high (z^(c+i)) (U z k u) = true) :
    ∃ l, ∀ z ≥ l, ∀ k, 1 ≤ k → k ≤ q z+2 →
      z^i * (Tally.yes (p z k)).card ≤ Fintype.card (α z) := by
  obtain ⟨l,hb⟩ := h (c+i)
  refine ⟨l+1,fun z hz k hk up ↦ ?_⟩
  have hle := (markov (le z k)).trans (hb z (by omega) k hk up)
  rw [pow_add,mul_assoc] at hle
  exact Nat.le_of_mul_le_mul_left hle (pow_pos (by omega : 0 < z) _)

end Moment

end Counting

end Proofs.BeeKEM.Security.Live.Phase.Private.Window
