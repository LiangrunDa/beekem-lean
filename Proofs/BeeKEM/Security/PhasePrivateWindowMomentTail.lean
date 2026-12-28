module

public import Proofs.BeeKEM.Security.PhasePrivateWindowMoment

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

theorem step (z i : Nat) (w : Option Nat) :
    pay (z^(i+1)) w ≤ pay (z^i) w + z * (if high (z^i) w then z^i else 0) := by
  rw [pow_succ']
  cases w with
  | none => simp [high,pay]
  | some u =>
    by_cases e : z^i ≤ u
    · simp only [high,pay,decide_eq_true e,ite_true]
      exact (min_le_left _ _).trans (Nat.le_add_left _ _)
    simp [high,pay,e,min_eq_right (le_of_not_ge e)]

theorem step_sum {β : Type} [Fintype β] (z i : Nat) (w : β → Option Nat) :
    (∑ u, pay (z^(i+1)) (w u)) ≤
      (∑ u, pay (z^i) (w u)) + z * (z^i * (Tally.yes (fun u ↦ high (z^i) (w u))).card) := by
  apply (Finset.sum_le_sum (s := Finset.univ) (fun u _ ↦ step z i (w u))).trans
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter,
    Finset.sum_const, smul_eq_mul, mul_comm _ (z^i)]
  exact le_rfl

variable (q : Nat → Nat) (U : Weight α)

theorem partial_bound {c : Nat} (h : Tail q U c) (i : Nat) :
    ∃ l, ∀ z ≥ l, ∀ k, 1 ≤ k → k ≤ q z+2 →
      (∑ u, pay (z^i) (U z k u)) ≤ (1+i*z)*(z^c * Fintype.card (α z)) := by
  induction i with
  | zero =>
    refine ⟨1,fun z hz k _ _ ↦ ?_⟩
    simp only [pow_zero,zero_mul,add_zero,one_mul]
    calc
      _ ≤ ∑ _ : α z, 1 := by
        apply Finset.sum_le_sum
        intro u _
        cases U z k u <;> simp [pay]
      _ = Fintype.card (α z) := by simp
      _ ≤ _ := Nat.le_mul_of_pos_left _ (pow_pos hz c)
  | succ i ih =>
    obtain ⟨l,le⟩ := ih
    obtain ⟨a,ge⟩ := h i
    refine ⟨max l a,fun z hz k hk up ↦ ?_⟩
    apply (step_sum z i (U z k)).trans
    apply (Nat.add_le_add (le z (le_of_max_le_left hz) k hk up)
      (Nat.mul_le_mul_left z (ge z (le_of_max_le_right hz) k hk up))).trans
    rw [← add_mul,Nat.succ_mul,← add_assoc]

theorem bounded {c : Nat} (h : Tail q U c) : Bound q U (c+2) := by
  intro i
  obtain ⟨l,le⟩ := partial_bound q U h i
  refine ⟨max l (i+1), fun z hz k hk up ↦ ?_⟩
  have hz' := le_of_max_le_right hz
  apply (le z (le_of_max_le_left hz) k hk up).trans
  rw [← mul_assoc,pow_add,mul_comm (z^c) (z^2)]
  refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ?_)
  calc
    1 + i * z ≤ (i+1)*z := by rw [add_mul, one_mul]; omega
    _ ≤ z^2 := by rw [sq]; exact Nat.mul_le_mul_right _ hz'

theorem iff_tail : (∃ c, Bound q U c) ↔ ∃ c, Tail q U c :=
  ⟨fun ⟨c,h⟩ ↦ ⟨c,tail q U h⟩,fun ⟨c,h⟩ ↦ ⟨c+2,bounded q U h⟩⟩

end Moment

end Counting

end Proofs.BeeKEM.Security.Live.Phase.Private.Window
