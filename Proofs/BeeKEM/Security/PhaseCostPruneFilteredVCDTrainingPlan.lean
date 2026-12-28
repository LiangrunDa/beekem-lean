module

public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredVCDTrainingRisk

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input.Training

open Wide Wide.Select Wide.Select.Common
open HeldOut (Trace)
open Pack (Feature)
open MeasureTheory IdealSecret SingleChallenge
open Batch.Path (Sources)
open Lottery.Retry (mean mean_const)
open Phase.Auto (Cuts)
open Residual (Amount magnitude)
open Oracle.RandomBits (SameTraining)

open Ordinary (Pairs Flags observation runs)
open Lottery.AddressSampler (finite)
open Pack.Keyed (Policy)
open Pack (Online)
open ByKey (Audit)

open BatchFit.Meter (Codes Fast)
open Peel (groups)

variable {bits m q B W w : Nat → Nat} {Y : Pairs bits m q w}

def count (m q : Nat → Nat) (i d : Nat) :=
  groups m q (rates i) (fun _ ↦ 1) d

theorem count_poly (pm : PolyBound m) (pq : PolyBound q) (i d : Nat) :
    PolyBound (count m q i d) :=
  Peel.groups_poly pm pq (rates_poly i) (PolyBound.const 1) d

def plans (m q : Nat → Nat) (i d : Nat) :
    Choices m q (count m q i d) (fun _ ↦ 1) :=
  fun z k ↦ Peel.plan (observation (m z) (q z))
    (VCD.action (observation (m z) (q z)) k)
    (Peel.positive m q (fun _ ↦ 1) (VCD.positive i) d z)

def extend (bits : Nat → Nat) (C : Choices m q B W) :
    Plans bits m q (fun _ ↦ 1) B W :=
  fun z k _ ↦ C z k

def codes (bits m q : Nat → Nat) (i d : Nat) :
    Codes (extend bits (plans m q i d)) :=
  Peel.Meter.codes (VCD.Meter.software
    (reader (m := m) (q := q) bits (fun _ ↦ 1))) (VCD.positive i) d

theorem fast (bits : Nat → Nat) (pm : PolyBound m) (pq : PolyBound q) (i d : Nat) :
    Fast (codes bits m q i d) :=
  Peel.Meter.fast _ (VCD.positive i) d pm pq (rates_poly i) (PolyBound.const 1)
    (VCD.Meter.fast pm pq (PolyBound.const 1).clog_two (Input.fast bits (fun _ ↦ 1) m q))

def Success (m q : Nat → Nat) (Y : Pairs bits m q w) : Prop :=
  ∃ i, ∃ E : Flags bits q w, Risk.SmallCount q E ∧ ∀ d, Trains (plans m q i d) Y E d

theorem trainable (pB : PolyBound B) (ok : Ideal.Width m q B Y) : Success m q Y := by
  obtain ⟨E,rare,all⟩ := ok
  obtain ⟨i,up⟩ := VCD.dominates (pB.add (PolyBound.const 1))
  refine ⟨i,E,rare,?_⟩
  intro d z k hk le f yes
  obtain ⟨allowed,narrow⟩ := all z k hk le
  have ready := ((to_profiles narrow allowed).mono (up z)).good
  have enough : trials m q (count m q i d) (fun _ ↦ 1) d z <
      2 ^ Peel.passes m q (rates i) (fun _ ↦ 1) d z := by
    have h := Peel.enough m q (rates i) (fun _ ↦ 1) d z
    exact lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by decide : 0 < 2)) h
  exact ready.proper (Y := logs Y z k ∘ f)
    (fun j ↦ Or.inl ⟨f j,yes j,rfl⟩) (VCD.positive i z) enough
    (Peel.positive m q (fun _ ↦ 1) (VCD.positive i) d z)

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input.Training
