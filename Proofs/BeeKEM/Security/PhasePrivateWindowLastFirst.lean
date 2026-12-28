module

public import Proofs.BeeKEM.Security.PhasePrivateWindowLastContact
public import Proofs.BeeKEM.Security.PhasePrivateIdealFirst

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Private.Window.Last.Moment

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

noncomputable def amount (B t : Nat → Nat) : Amount :=
  Randomize.avg (count r) fun j ↦ Cap.amount q fun z k ↦
    First.excess (Contact.draw (S.S z) (bits z) (m z) (q z) (h z))
      (Overlap.observe hh S f X z k j) (q z) k (B z) (t z)

def Bound : Prop :=
  ∃ B, PolyBound B ∧ ∀ t, PolyBound t →
    UniformSmall (magnitude (amount hh S f r X B t))

section Counts

variable {r w : Nat → Nat} {Y : Nat → Nat → Ordinary.Pairs bits m q w}
    (D : Nat → DrawCode r σ)
    (V : ∀ a j, Learning.Meter.TraceCode (Training.Meter.records (Y a j)))
    (pw : ∀ z, 0 < w z)

def high (i d z k : Nat) (j : Fin (count r z)) : Bool :=
  decide (Filtered.VCD.budget i z * widthOf bits q w z ^ Filtered.VCD.budget d z <
    ∑ s, (WidthTest.test D V pw d z k (j,s)).value)

def Counts : Prop :=
  ∃ i, ∀ d, Filtered.Risk.SmallCount q (high D V pw i d)

theorem high_eq (i d z k : Nat) (le : k ≤ q z+2) :
    high D V pw i d z k =
      First.high r (fun j z k ↦ Y k j z k) i d z k := by
  funext j
  simp only [high,WidthTest.value,cap,min_eq_left le,First.high,First.Meter.heavy]
  rfl

theorem counts_iff :
    Counts D V pw ↔ First.Low r (fun j z k ↦ Y k j z k) := by
  unfold Counts First.Low Filtered.Risk.SmallCount
  apply exists_congr
  intro i
  apply forall_congr'
  intro d
  apply forall_congr'
  intro u
  apply exists_congr
  intro l
  refine forall_congr' fun z ↦ forall_congr' fun _ ↦ forall_congr' fun k ↦
    forall_congr' fun _ ↦ forall_congr' fun le ↦ ?_
  rw [high_eq D V pw i d z k le]

end Counts

variable (Y : Training.Panel.Players P bits m q)
    (run : ∀ a j z, Y a j z = restrictPlayer a (X j z))

include run in
theorem bound_iff : Bound hh S f r X ↔ First.Bounded hh S.K S.e S.S f r Y := by
  have eq (B t : Nat → Nat) :
      amount hh S f r X B t = First.average hh S.K S.e S.S f r Y B t := by
    funext z k
    apply congrArg Lottery.Retry.mean
    funext j
    let a := cap (q z+1) k
    have read : Overlap.observe hh S f X z a j.val = Contact.reader hh S.K S.e f Y z a j.val := by
      funext v
      rw [Contact.reader,run]
      exact (single (protocol S hh m q z) (f z) (X j.val z) a
        (v.1,cat v.2 (fun _ _ ↦ false))).symm
    change First.excess _ (Overlap.observe hh S f X z a j.val) _ _ _ _ = _
    rw [read]
    rfl
  simp only [Bound,First.Bounded,eq]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
    (pm : PolyBound m) (pq : PolyBound q)
    (lim : ∀ a j z t, Game.QueryBound (Y a j z t) (q z+1))

include run

theorem counts_bound (D : Nat → DrawCode r σ)
    (V : ∀ a j, Learning.Meter.TraceCode (Training.Meter.records
      (Ordinary.runs hh S.K S.e f (Y a j) (S.T.draws m q h)))) :
    Counts D V (S.T.positive m q h) ↔ Bound hh S f r X := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [bound_iff hh S f r X Y run,counts_iff]
  exact First.low_iff (S.law.exact m q h S.independent) (S.T.positive m q h)

include pm pq lim

theorem bound_rare : Bound hh S f r X ↔ Rare hh S f r X := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [bound_iff hh S f r X Y run,rare_iff hh S f r X Y run]
  exact First.first_iff pm pq (fun z k _ _ j ↦ lim k j.val z)

theorem of_frequent (ok : Overlap.Frequent hh S f r X) : Bound hh S f r X :=
  (bound_rare hh S f r X Y run pm pq lim).mpr
    (Overlap.rare hh S f r X Y run pm pq lim ok)

end Proofs.BeeKEM.Security.Live.Phase.Private.Window.Last.Moment
