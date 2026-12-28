module

public import Proofs.BeeKEM.Security.PhaseCostLearningGenerator

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.Meter

open IdealSecret Wide Wide.Select Wide.Select.Common
open Wide.Select.Common.Pack.Keyed (Policy)
open Wide.Select.Common.Pack.Keyed.Meter (Routine Builder)
open Wide.Select.Common.Pack.Meter (Slicer)
open Cost (Tick ViewBound)
open Lottery (Short)

open MeasureTheory Batch.Path
open Phase.Auto (Cuts)
open Grouped.Meter (Schedules Timely)
open Wide.Select.Meter (Actor)
open Wide.Select.Meter.Actor (DerivedCode FlexPrice)
open Lottery.AddressSampler (finite)
open scoped ENNReal

open Cost.Path (table_value table_steps)
open Select.Meter.Log (fillBound fill_poly)
open Lottery.AddressSampler (finite_prod finite_preserving)

namespace Generator

variable {α β : Type} (A : Generator (α × β))

def first : Generator α where
  width := A.width
  pos := A.pos
  read s :=
    let a := A.read s
    ⟨a.value.1,a.steps+1⟩

theorem law_first [MeasurableSpace α] [MeasurableSpace β] {μ : Measure (α × β)}
    (ok : A.Law μ) : A.first.Law (μ.map Prod.fst) :=
  (show MeasurePreserving Prod.fst μ (μ.map Prod.fst) from ⟨measurable_fst,rfl⟩).comp ok

theorem Fast.first {α β : Nat → Type} {A : ∀ z, Generator (α z × β z)}
    (a : Fast A) : Fast (fun z ↦ (A z).first) := by
  obtain ⟨p,pp,u⟩ := a.cost
  exact ⟨a.short,_,pp.add (PolyBound.const 1),fun z i ↦ Nat.succ_le_succ (u z i)⟩

end Generator

structure Primitive (P : Nat → Suite) where
  pairs : ∀ z, Generator (Batch.Pair (P z))
  keys : ∀ z, Generator (P z).DK
  coins : ∀ z, Generator (P z).Coins

namespace Primitive

variable {P : Nat → Suite} (T : Primitive P)

structure Fast : Prop where
  pairs : Generator.Fast T.pairs
  keys : Generator.Fast T.keys
  coins : Generator.Fast T.coins

variable (m q h : Nat → Nat)

def origin (z : Nat) : Generator (Batch.Root.Origin (P z)) :=
  (T.pairs z).first.both (T.pairs z)

def inventory (z : Nat) : Generator (Names (P z) (m z) (q z) (h z)) :=
  (T.pairs z).array (Wide.code (m z) (q z) (h z))

def extra (z : Nat) : Generator (Batch.Pool.Extra (P z) (sizes m q h z)) :=
  ((T.keys z).vector (sizes m q h z)).both ((T.coins z).vector (sizes m q h z))

def row (z : Nat) : Generator (Row (P z) (m z) (q z) (h z)) :=
  (T.origin z).both ((T.extra m q h z).vector (h z))

def protocol (z : Nat) : Generator (Draw (P z) (m z) (q z) (h z)) :=
  (T.inventory m q h z).both ((T.row m q h z).vector (q z+1))

abbrev width (z : Nat) := (T.protocol m q h z).width

theorem positive (z : Nat) : 0 < T.width m q h z := (T.protocol m q h z).pos

def draws : Drawers P m q h (T.width m q h) := fun z ↦ (T.protocol m q h z).get

def program : TapeCode (T.draws m q h) where
  draw z := (T.protocol m q h z).read
  correct _ _ := rfl

variable {T m q h}

theorem Fast.protocol (ready : T.Fast) (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h) :
    Generator.Fast (T.protocol m q h) := by
  have size := sizes_poly pm pq ph
  have head := ready.pairs.first.both ready.pairs
  have labels := ready.pairs.array (fun z ↦ Wide.code (m z) (q z) (h z)) size
  have layers := (ready.keys.vector size).both (ready.coins.vector size)
  exact labels.both ((head.both (layers.vector ph)).vector (pq.add (PolyBound.const 1)))

theorem Fast.short (ready : T.Fast) (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h) :
    Short (T.width m q h) := (ready.protocol pm pq ph).short

theorem Fast.program (ready : T.Fast) (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h) :
    (T.program m q h).Fast := (ready.protocol pm pq ph).cost

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

structure Law (T : Primitive P) (S : ∀ z, Sources (P z) Unit) : Prop where
  pairs : ∀ z, (T.pairs z).Law (S z).pairs
  keys : ∀ z, (T.keys z).Law (S z).keys
  coins : ∀ z, (T.coins z).Law (S z).coins

variable {S : ∀ z, Sources (P z) Unit} (m q h)
    (root : ∀ z, (S z).root = ((S z).pairs.map Prod.fst).prod (S z).pairs)

include root in
theorem Law.exact (law : T.Law S) : HeldOut.Exact (T.draws m q h) S := by
  intro z
  have head : (T.origin z).Law (S z).root := by
    rw [root]
    exact Generator.law_both _ _ (Generator.law_first _ (law.pairs z)) (law.pairs z)
  have orig : (T.inventory m q h z).Law (namesLaw (S z) (m z) (q z) (h z)) :=
    Generator.law_array _ (Wide.code (m z) (q z) (h z)) (law.pairs z)
  have more : (T.extra m q h z).Law
      (Batch.Pool.extras (P := P z) (S z).keys (S z).coins (sizes m q h z)) :=
    Generator.law_both _ _ (Generator.law_vector _ _ (law.keys z))
      (Generator.law_vector _ _ (law.coins z))
  have one : (T.row m q h z).Law (rowLaw (S z) (m z) (q z) (h z)) :=
    Generator.law_both _ _ head (Generator.law_vector _ _ more)
  exact Generator.law_both _ _ orig (Generator.law_vector _ _ one)

end Primitive

end Proofs.BeeKEM.Security.Live.Phase.Learning.Meter
