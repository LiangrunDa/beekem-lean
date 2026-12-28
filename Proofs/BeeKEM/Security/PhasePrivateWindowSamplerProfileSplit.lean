module

public import Proofs.BeeKEM.Security.PhasePrivateWindowSamplerProfileClear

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

open Tally (distance margin portion)

noncomputable def outside (r : Nat → Nat) : Amount :=
  Cap.amount q fun z k ↦ margin (Private.direct S hh f X r z k)

noncomputable def inside : Amount :=
  Cap.amount q fun z k ↦ diff (fun b ↦
    average (survival (count s z) (tries d z)) (keeps G hh S f X z k b))

noncomputable def restricted : Amount :=
  Cap.amount q fun z k ↦ gap (keeps G hh S f X z k) (count s z) (d z)

theorem outside_iff (r : Nat → Nat) :
    UniformSmall (magnitude (outside hh S f X r)) ↔ Tally.FiniteBalance q (Private.direct S hh f X r) := by
  rw [UniformSmall.iff_accuracy]
  simp only [Tally.FiniteBalance,Accuracy,magnitude,outside,Cap.amount,
    Tally.numeric _ (Counting.positive S m q h r _)]
  apply forall_congr'
  intro i
  constructor
  · rintro ⟨l,h⟩
    refine ⟨l,fun z hz k hk up ↦ ?_⟩
    exact (show cap (q z+1) k = k from min_eq_left up) ▸ h z hz k hk
  rintro ⟨l,h⟩
  exact ⟨l,fun z hz k hk ↦ h z hz _ (cap_pos _ hk) (cap_le _ _)⟩

include hd

theorem separate (z k : Nat) (b : Bool) :
    average (survival (count s z) (tries d z)) (total G hh S f X z k b) =
      average (survival (count s z) (tries d z)) (keeps G hh S f X z k b) +
      portion (Private.direct S hh f X r z k b) := by
  rw [average,average,portion,Tally.yes,Finset.natCast_card_filter,← add_div,← Finset.sum_add_distrib]
  apply congrArg (· / _)
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases lost : Private.direct S hh f X r z k b u = true
  · rw [no_hits _ _ _ _ _ _ _ _ _ lost, survival_zero (Private.positive s z),keeps,
      ite_eq_left lost,ite_eq_left lost, survival,Nat.sub_self,Nat.cast_zero,
      zero_pow (tries_pos d hd z).ne',zero_div,zero_add]
  simp [keeps,lost]

theorem result (z k : Nat) :
    remainder G d hh S f X z k - outside hh S f X r z k = inside G d hh S f X z k := by
  simp only [remainder, outside, inside, Cap.amount, margin, diff,separate G d hh S f X hd]
  ring

theorem restricted_bound : UpTo (magnitude (inside G d hh S f X))
    (magnitude (restricted G d hh S f X)) :=
  transfer d hd s q (keeps G hh S f X)

def Matching (i : Nat) : Prop :=
  ∃ l, ∀ z ≥ l, ∀ k, 1 ≤ k → k ≤ q z+2 → ∀ a, d z * a < count s z →
    z^i * distance (cleared G hh S f X z k a) ≤ Fintype.card (Tickets S m q h r z)

theorem matching_iff (i : Nat) :
    Matching G d hh S f X i ↔ Accuracy i (magnitude (restricted G d hh S f X)) :=
  accuracy_iff d hd (Counting.positive S m q h r) _ _ (cleared_eq G hh S f X) i

theorem reduce {p : Amount} (close : Residual.Close p (remainder G d hh S f X)) :
    UpTo (magnitude (fun z k ↦ p z k - outside hh S f X r z k))
      (magnitude (restricted G d hh S f X)) := by
  apply UpTo.trans _ (restricted_bound G d hh S f X hd)
  apply close_up
  unfold Residual.Close
  simpa only [← result G d hh S f X hd, sub_sub_sub_cancel_right] using
    (show UniformSmall (magnitude (fun z k ↦ p z k - remainder G d hh S f X z k)) from close)

end Profile

end Sampler

end Proofs.BeeKEM.Security.Live.Phase.Private.Window
