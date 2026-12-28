module

public import Proofs.BeeKEM.Security.PhasePrivateWindowLastFirst
public import Proofs.BeeKEM.Security.PhasePrivateWindowGrowth

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Private.Window.Last.Growth

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Meter (Actor)
open Oracle
open Learning Learning.BatchFit Learning.BatchFit.Prune
open Sampling (Setup)
open Learning.BatchFit.Prune.Filtered.VCD.Input
open Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Meter
  (seeds steps plainTrace derivedTrace mode)

open Training.Panel
open Residual (Amount magnitude)
open Private.Ideal

variable {P : Nat → Suite} {bits m q h r : Nat → Nat} {σ : Nat → Type}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (r : Nat → Nat) (X : Nat → Derived.Actors P bits m q)

noncomputable def miss (i d : Nat) : Amount :=
  Randomize.avg (count r) fun j ↦ Cap.amount q fun z k ↦
    Diagonal.chance (Contact.draw (S.S z) (bits z) (m z) (q z) (h z))
      (Overlap.observe hh S f X z k j) (q z) k (Filtered.VCD.budget i z) (Diagonal.length m q i d z)

noncomputable def statistic (t : Nat → Nat) : Amount :=
  Randomize.avg (count r) fun j ↦ Cap.amount q fun z k ↦
    First.expected (Contact.draw (S.S z) (bits z) (m z) (q z) (h z))
      (Overlap.observe hh S f X z k j) (q z) k (t z)

def Adequate : Prop :=
  ∀ d, ∃ i, Accuracy (d+2) (magnitude (miss hh S f r X i d))

def Scaled : Prop :=
  ∀ d, ∃ i l : Nat, ∀ z ≥ l, ∀ k, 1 ≤ k →
    (z:ℝ)^(d+2) * (2 * statistic hh S f r X (Diagonal.length m q i d) z k) ≤ Filtered.VCD.budget i z

def Sublinear : Prop :=
  ∃ (a : Nat) (p : Nat → Nat), PolyBound p ∧ ∀ t, PolyBound t →
    ∃ l, ∀ z ≥ l, ∀ k, 1 ≤ k →
      (statistic hh S f r X t z k)^(a+1) ≤ (p z:ℝ)*(t z:ℝ)^a

def stopped (X : Nat → Derived.Actors P bits m q) : Training.Panel.Players P bits m q :=
  fun a j z ↦ restrictPlayer a (X j z)

section Read

variable (Y : Training.Panel.Players P bits m q)
    (run : ∀ a j z, Y a j z = restrictPlayer a (X j z))

include run

omit [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins] in
theorem read (z k j : Nat) :
    Overlap.observe hh S f X z k j = Contact.reader hh S.K S.e f Y z k j := by
  funext v
  rw [Contact.reader,run]
  exact (single (protocol S hh m q z) (f z) (X j z) k
    (v.1,cat v.2 (fun _ _ ↦ false))).symm

theorem miss_eq (i d : Nat) :
    miss hh S f r X i d = Diagonal.miss hh S.K S.e S.S f r Y i d := by
  funext z k
  apply congrArg Lottery.Retry.mean
  funext j
  let a := cap (q z+1) k
  change Diagonal.chance _ (Overlap.observe hh S f X z a j.val) _ _ _ _ = _
  rw [read hh S f X Y run]
  rfl

theorem statistic_eq (t : Nat → Nat) :
    statistic hh S f r X t = Diagonal.statistic hh S.K S.e S.S f r Y t := by
  funext z k
  apply congrArg Lottery.Retry.mean
  funext j
  let a := cap (q z+1) k
  change First.expected _ (Overlap.observe hh S f X z a j.val) _ _ _ = _
  rw [read hh S f X Y run]
  rfl

theorem adequate_iff : Adequate hh S f r X ↔ Diagonal.Adequate hh S.K S.e S.S f r Y := by
  simp only [Adequate,Diagonal.Adequate,miss_eq hh S f r X Y run]

theorem scaled_iff : Scaled hh S f r X ↔ Diagonal.Scaled hh S.K S.e S.S f r Y := by
  simp only [Scaled,Diagonal.Scaled,statistic_eq hh S f r X Y run]

theorem sublinear_iff :
    Sublinear hh S f r X ↔ Diagonal.Sublinear hh S.K S.e S.S f r Y := by
  simp only [Sublinear,Diagonal.Sublinear,statistic_eq hh S f r X Y run]

end Read

variable {hh S f r X}

theorem of_bound (ok : Moment.Bound hh S f r X) : Sublinear hh S f r X :=
  (sublinear_iff hh S f r X (stopped X) (fun _ _ _ ↦ rfl)).mpr
    (Diagonal.of_first ((Moment.bound_iff hh S f r X (stopped X) (fun _ _ _ ↦ rfl)).mp ok))

theorem Sublinear.scaled (pm : PolyBound m) (pq : PolyBound q)
    (ok : Sublinear hh S f r X) : Scaled hh S f r X :=
  (scaled_iff hh S f r X (stopped X) (fun _ _ _ ↦ rfl)).mpr
    (Diagonal.Sublinear.scaled pm pq
      ((sublinear_iff hh S f r X (stopped X) (fun _ _ _ ↦ rfl)).mp ok))

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem Scaled.adequate (ok : Scaled hh S f r X) : Adequate hh S f r X := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  exact (adequate_iff hh S f r X (stopped X) (fun _ _ _ ↦ rfl)).mpr
    (((scaled_iff hh S f r X (stopped X) (fun _ _ _ ↦ rfl)).mp ok).adequate)

theorem Sublinear.adequate (pm : PolyBound m) (pq : PolyBound q)
    (ok : Sublinear hh S f r X) : Adequate hh S f r X :=
  (ok.scaled pm pq).adequate

end Proofs.BeeKEM.Security.Live.Phase.Private.Window.Last.Growth
