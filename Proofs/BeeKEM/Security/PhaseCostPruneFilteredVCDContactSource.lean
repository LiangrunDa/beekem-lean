module

public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredVCDContactBatch

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Panel.Contact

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

open Neighborhood (Coord)

variable {P : Suite} {m q h n : Nat}
    [MeasurableSpace P.PK] [MeasurableSpace P.SK] [MeasurableSpace P.DK]
    [MeasurableSpace P.Coins]
    (G : Data (User m) (Draw P m q h) P n)
    (S : Sources P Unit) (f : Transform (Draw P m q h) n)
    (A : Derived.Tagged P n m q) (k : Nat)

abbrev Tape (P : Suite) (n m q h : Nat) := Draw P m q h × (Fin (q+1) → Bits n)

noncomputable def draw (n m q h : Nat) : Measure (Tape P n m q h) :=
  (Wide.draws S m q h).prod (block (uniform n) (q+1))

instance isProbability (S : Sources P Unit) (n m q h : Nat) :
    IsProbabilityMeasure (draw S n m q h) := by
  unfold draw
  infer_instance

def record (x : Tape P n m q h) : Trace m :=
  Joint.run k G f A (x.1,cat x.2 (fun _ _ ↦ false)) false

variable [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]
    (limit : ∀ a, Game.QueryBound (A a) (q+1))

include limit

theorem at_prefix (t : Nat) (E : Set (Fin t → Trace m)) :
    (Measure.pi fun _ : Fin t ↦ law (Wide.draws S m q h) (uniform n)).real
      ((fun ω i ↦ Joint.run k G f A (ω i) false) ⁻¹' E) =
    (Measure.pi fun _ : Fin t ↦ draw S n m q h).real ((fun ω ↦ record G f A k ∘ ω) ⁻¹' E) := by
  let clip := fun y : Nat → Bits n ↦ fun i : Fin (q+1) ↦ y i.val
  let cut := fun (ω : Fin t → Coins (Draw P m q h) (Bits n)) i ↦ Prod.map id clip (ω i)
  let event := (fun ω : Fin t → Tape P n m q h ↦ record G f A k ∘ ω) ⁻¹' E
  have hit : (fun (ω : Fin t → Coins (Draw P m q h) (Bits n)) i ↦
      Joint.run k G f A (ω i) false) ⁻¹' E = cut ⁻¹' event := by
    ext ω
    apply iff_of_eq
    apply congrArg (· ∈ E)
    funext j
    exact congrFun (Joint.joint_prefix k G f A limit (ω j)
      ((ω j).1,cat (clip (ω j).2) (fun _ _ ↦ false))
      ⟨rfl,fun i hi ↦ (cat_before (clip (ω j).2) (fun _ _ ↦ false) ⟨i,hi⟩).symm⟩) false
  rw [hit]
  have src := (MeasurePreserving.id (Wide.draws S m q h)).prod
    (head_preserving (uniform n) (q+1))
  have many := measurePreserving_pi (fun _ : Fin t ↦ law (Wide.draws S m q h) (uniform n))
    (fun _ ↦ draw S n m q h) (f := fun _ ↦ Prod.map id clip) (fun _ ↦ src)
  have : Countable (Tape P n m q h) := by unfold Tape; infer_instance
  have : Countable (Fin t → Tape P n m q h) := by infer_instance
  have : MeasurableSingletonClass (Draw P m q h) := by infer_instance
  have : MeasurableSingletonClass (Tape P n m q h) := by unfold Tape; infer_instance
  have : MeasurableSingletonClass (Fin t → Tape P n m q h) := by infer_instance
  exact many.measureReal_preimage (Set.to_countable event).measurableSet.nullMeasurableSet

theorem probability_le {B M : Nat} (H : Coord m q → Bool) (t : Nat) (up : B+B ≤ M) :
    probability G S f A k M t ≤
      factor t * penalty (draw S n m q h) (record G f A k) H k B :=
  (at_prefix G S f A k limit t {Y | pass q k M Y = false}).le.trans
    (batch _ _ _ _ _ up)

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Panel.Contact
