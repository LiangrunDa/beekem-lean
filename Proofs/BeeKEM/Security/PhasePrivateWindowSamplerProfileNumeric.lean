module

public import Proofs.BeeKEM.Security.PhasePrivateWindowSamplerProfileLaw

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

variable (G : Sampler m q r s L W) (d : Nat → Nat)
    (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (X Y : Nat → Derived.Actors P bits m q)
    (A : Original P bits m σ r) (T : Tagged P bits m q σ r)

namespace Profile

open Lottery.Retry (hits mean_diff)
open Counting (Tickets)
open scoped ENNReal

variable (hd : ∀ z, 0 < d z)

open Finset
open Tally (distance)

def At (i : Nat) : Prop :=
  ∃ l, ∀ z ≥ l, ∀ k, 1 ≤ k → k ≤ q z+2 → ∀ a, d z * a < count s z →
    z^i * distance (marked G hh S f X z k a) ≤ Fintype.card (Tickets S m q h r z)

theorem numeric {α : Type} [Fintype α] (T : Bool → α → Nat)
    (pos : 0 < Fintype.card α) (w d z i : Nat) :
    (z : ℝ≥0∞)^i * ENNReal.ofReal |gap T w d| ≤ 1 ↔ z^i * radius T w d ≤ Fintype.card α := by
  rw [gap,abs_of_nonneg (by positivity),← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ z), ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_one,← mul_div_assoc,div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast Iff.rfl

include hd

theorem accuracy_iff {α : Nat → Type} [∀ z, Fintype (α z)] {s q : Nat → Nat}
    (pos : ∀ z, 0 < Fintype.card (α z)) (U : ∀ z, Nat → Bool → α z → Nat)
    (p : ∀ z, Nat → Nat → Bool → α z → Bool)
    (eqv : ∀ z k a, a < count s z → p z k a = fun b ↦ below (U z k b) a) (i : Nat) :
    (∃ l, ∀ z ≥ l, ∀ k, 1 ≤ k → k ≤ q z+2 → ∀ a, d z * a < count s z →
      z^i * distance (p z k a) ≤ Fintype.card (α z)) ↔
      Accuracy i (magnitude (Cap.amount q (fun z k ↦ gap (U z k) (count s z) (d z)))) := by
  simp only [Accuracy,magnitude,Cap.amount,numeric _ (pos _)]
  constructor
  · rintro ⟨l,h⟩
    refine ⟨l,fun z hz k hk ↦ ?_⟩
    let t := clipped q z k
    let V := U z t
    let c := limit (count s z) (d z)
    obtain ⟨a,ha,eq⟩ := exists_mem_eq_sup (range c)
      (nonempty_range_iff.mpr (Nat.succ_ne_zero _))
      (fun a ↦ distance (fun b ↦ below (V b) a))
    have lt := mem_range.mp ha
    have hw := Private.positive s z
    have le := h z hz t (cap_pos _ hk) (cap_le _ _) a ((lt_limit hw (hd z) a).mp lt)
    rw [eqv _ _ _ (lt.trans_le (limit_le hw _))] at le
    change z^i * radius V (count s z) (d z) ≤ _
    rw [radius,eq]
    exact le
  rintro ⟨l,h⟩
  refine ⟨l,fun z hz k hk up a ha ↦ ?_⟩
  have hw := Private.positive s z
  have lt := (lt_limit hw (hd z) a).mpr ha
  rw [eqv _ _ _ (lt.trans_le (limit_le hw _))]
  have hb := h z hz k hk
  rw [show cap (q z+1) k = k from min_eq_left up] at hb
  exact (Nat.mul_le_mul_left _ (le_sup (f := fun a ↦ distance
    (fun b ↦ below (U z k b) a)) (mem_range.mpr lt))).trans hb

theorem at_iff (i : Nat) :
    At G d hh S f X i ↔ Accuracy i (magnitude (discrepancy G d hh S f X)) :=
  accuracy_iff d hd (Counting.positive S m q h r) _ _ (marked_eq G hh S f X) i

end Profile

end Sampler

end Proofs.BeeKEM.Security.Live.Phase.Private.Window
