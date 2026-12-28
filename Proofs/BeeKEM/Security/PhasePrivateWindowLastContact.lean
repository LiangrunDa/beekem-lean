module

public import Proofs.BeeKEM.Security.PhasePrivateWindowLastMain
public import Proofs.BeeKEM.Security.PhasePrivateIdealContact

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Private.Window.Last.Overlap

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

def observe (z k j : Nat) (v : Contact.Tape (P z) (bits z) (m z) (q z) (h z)) :=
  front k (Contact.record (protocol S hh m q z) (f z) (X j z) k v)

noncomputable def amount (H : Contact.Masks m q) (B : Nat → Nat) : Amount :=
  Randomize.avg (count r) fun j ↦ Cap.amount q fun z k ↦
    Contact.penalty (Contact.draw (S.S z) (bits z) (m z) (q z) (h z))
      (observe hh S f X z k j) (H z k j) k (B z)

def Frequent : Prop :=
  ∃ H B, PolyBound B ∧ UniformSmall (magnitude (amount hh S f r X H B))

variable (Y : Training.Panel.Players P bits m q)
    (run : ∀ a j z, Y a j z = restrictPlayer a (X j z))

include run in
theorem amount_eq (H : Contact.Masks m q) (B : Nat → Nat) :
    amount hh S f r X H B = Contact.cost hh S.K S.e S.S f r Y H B := by
  funext z k
  apply congrArg Lottery.Retry.mean
  funext j
  let a := cap (q z+1) k
  have eq : observe hh S f X z a j.val = Contact.reader hh S.K S.e f Y z a j.val := by
    funext v
    rw [Contact.reader,run]
    exact (single (protocol S hh m q z) (f z) (X j.val z) a
      (v.1,cat v.2 (fun _ _ ↦ false))).symm
  change Contact.penalty _ (observe hh S f X z a j.val) _ _ _ = _
  rw [eq]
  rfl

include run in
theorem frequent_iff :
    Frequent hh S f r X ↔ Contact.Criterion hh S.K S.e S.S f r Y := by
  simp only [Frequent,Contact.Criterion,Contact.Heavy,amount_eq hh S f r X Y run]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
    (pm : PolyBound m) (pq : PolyBound q)
    (lim : ∀ a j z t, Game.QueryBound (Y a j z t) (q z+1))

include run pm pq

include lim in
theorem rare (good : Frequent hh S f r X) : Rare hh S f r X := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  apply (rare_iff hh S f r X Y run).mpr
  exact ((frequent_iff hh S f r X Y run).mp good).rareWindow pm pq
    (fun z k _ _ j ↦ lim k j.val z)

theorem few_iff (D : Nat → DrawCode r σ)
    (V : ∀ a j, Learning.Meter.TraceCode (Training.Meter.records
      (Ordinary.runs hh S.K S.e f (Y a j) (S.T.draws m q h)))) :
    ContactTest.Few D V (S.T.positive m q h) ↔ Frequent hh S f r X := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [frequent_iff hh S f r X Y run]
  exact ContactTest.few_iff hh pm pq D V _ (S.law.exact m q h S.independent)

end Proofs.BeeKEM.Security.Live.Phase.Private.Window.Last.Overlap
