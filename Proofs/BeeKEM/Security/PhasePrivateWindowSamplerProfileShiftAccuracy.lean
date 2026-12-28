module

public import Proofs.BeeKEM.Security.PhasePrivateWindowSamplerProfileShiftEstimate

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

namespace Shift

variable (only : Bool)

def curve (z k : Nat) :=
  if only then cleared G hh S f X z k else marked G hh S f X z k

def sizes (z k : Nat) :=
  if only then keeps G hh S f X z k else total G hh S f X z k

theorem sizes_bound (z k : Nat) (b : Bool) (u : Tickets S m q h r z) :
    sizes G hh S f X only z k b u ≤ count s z := by
  have ub : total G hh S f X z k b u ≤ count s z :=
    (Nat.le_add_left _ _).trans (Lottery.Retry.split (trials G hh S f X z k b u)).le
  cases only
  · exact ub
  change keeps G hh S f X z k b u ≤ _
  rw [keeps]
  split
  · exact le_rfl
  exact ub

theorem curve_eq (z k t : Nat) (lt : t < count s z) :
    curve G hh S f X only z k t = fun b ↦ below (sizes G hh S f X only z k b) t := by
  cases only
  · exact marked_eq _ _ _ _ _ _ _ _ lt
  exact cleared_eq _ _ _ _ _ _ _ _ lt

def At (v : Bool) (i : Nat) : Prop :=
  ∃ l, ∀ z ≥ l, ∀ k, 1 ≤ k → k ≤ q z+2 →
    Fits (curve G hh S f X only z k) (count s z) (d z) (z+1) z i v

noncomputable def value : Amount :=
  Cap.amount q fun z k ↦ diff (fun b ↦
    average (survival (count s z) (tries d z)) (sizes G hh S f X only z k b))

noncomputable def excess (v : Bool) (p : Amount) (z k : Nat) : ℝ≥0∞ :=
  ENNReal.ofReal (bias v (p z k) - 1/(2:ℝ)^(z+1))

theorem accuracy (v : Bool) (i : Nat) (test : At G d hh S f X only v i) (hd : ∀ z, 0 < d z) :
    Accuracy i (excess v (value G d hh S f X only)) := by
  obtain ⟨l,bound⟩ := test
  refine ⟨l,fun z hz k hk ↦ ?_⟩
  rw [excess,← ENNReal.ofReal_natCast,← ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ z),
    ← ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_le_one]
  exact estimate (curve G hh S f X only z (clipped q z k))
    (sizes G hh S f X only z (clipped q z k)) (Private.positive s z) (hd z) (Counting.positive S m q h r z)
    (curve_eq G hh S f X only z (clipped q z k))
    (sizes_bound G hh S f X only z (clipped q z k)) (z+1) z i v
    (bound z hz _ (cap_pos _ hk) (cap_le _ _))

theorem slack (v : Bool) (p : Amount) :
    UpTo (Residual.deficit (turn v p)) (excess v p) := by
  refine ⟨fun z _ ↦ ENNReal.ofReal (1/(2:ℝ)^(z+1)),
    ⟨_,Lottery.Retry.exponential,fun _ _ _ ↦ le_rfl⟩,fun z k _ ↦ ?_⟩
  unfold Residual.deficit excess
  apply le_trans _ ENNReal.ofReal_add_le
  rw [sub_add_cancel]
  cases v <;> simp [turn,bias]

end Shift

end Profile

end Sampler

end Proofs.BeeKEM.Security.Live.Phase.Private.Window
