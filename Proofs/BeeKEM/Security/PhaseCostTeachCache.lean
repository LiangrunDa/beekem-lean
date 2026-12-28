module

public import Proofs.BeeKEM.Security.PhaseLearningTeachPlan
public import Proofs.BeeKEM.Security.PhaseCostLearningBatch
public import Proofs.BeeKEM.Security.CommonPackFeatureCost

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.Teach.Meter

open IdealSecret Wide Wide.Select Wide.Select.Common
open Wide.Select.Common.Pack.Keyed (Policy)
open Wide.Select.Common.Pack.Keyed.Meter (Routine Builder)
open Wide.Select.Common.Pack.Meter (Slicer)
open Cost (Tick ViewBound)
open Lottery (Short)
open Pack.Feature (Cell)
open HeldOut (Trace)
open Cost.Path (table_value table_steps)
open Select.Meter.Log (fillBound fill_poly testSome testSome_value testSome_steps testBound test_poly)
open Learning.Meter (TraceCode close close_value closeBound close_steps close_poly)

variable {m q B W p t : Nat}

structure Code (C : Plan m q B W) where
  field : Pack.Feature.Program C.field
  keep : Trace m → Tick Bool
  group : Trace m → Tick (Fin B)
  keep_value : ∀ v, (keep v).value = C.keep v
  group_value : ∀ v, (group v).value = C.group v

structure Entry (m q B W : Nat) where
  keep : Bool
  group : Fin B
  needs : Mask m q
  tags : Wide.Slot q → Fin W

variable {C : Plan m q B W}

def snapshot (C : Plan m q B W) (v : Trace m) : Entry m q B W where
  keep := C.keep v
  group := C.group v
  needs := Learning.least q v
  tags s := C.field.get s (Pack.throughRow s v.log)

def compareCost (B W : Nat) := Nat.clog 2 B + Nat.clog 2 W + 12

def Entry.mark (E : Entry m q B W) (i : Fin B) (c : Cell m q W) : Tick Bool :=
  let hit := match c with
    | .inl u => E.needs.initial u
    | .inr (s,w) => E.needs.row s && (E.tags s == w)
  ⟨E.keep && (E.group == i) && hit,compareCost B W⟩

theorem mark_value (v : Trace m) (i : Fin B) (c : Cell m q W) :
    ((snapshot C v).mark i c).value = C.mark v i c := by
  rcases c with u | ⟨s,w⟩ <;> rfl

namespace Code

variable (U : Code C)

structure Within (p : Nat) : Prop where
  field : U.field.Within p
  keep : ∀ v, v.log.length ≤ q+1 → ViewBound v.log (q+1) → (U.keep v).steps ≤ p
  group : ∀ v, v.log.length ≤ q+1 → ViewBound v.log (q+1) → (U.group v).steps ≤ p

def tags (v : Trace m) : Tick (Wide.Slot q → Fin W) :=
  Cost.Path.table fun s ↦
    let xs := Slicer.through.take s v.log
    let a := U.field.run s xs.value
    ⟨a.value,xs.steps+a.steps+2⟩

theorem tags_value (v : Trace m) : (U.tags v).value = (snapshot C v).tags := by
  simp only [tags,table_value,Slicer.value,U.field.value,snapshot]

def tagCost (q p : Nat) := fillBound (q+1) (Slicer.price q+p+2)

theorem tags_steps (price : U.Within p) (v : Trace m) (len : v.log.length ≤ q+1)
    (views : ViewBound v.log (q+1)) :
    (U.tags v).steps ≤ tagCost q p := by
  apply table_steps
  intro s
  obtain ⟨l,h⟩ := Slicer.through.limits s v.log len views
  exact Nat.add_le_add_right (Nat.add_le_add (Slicer.through_within s v.log len views)
    (price.field s _ l h)) 2

def save (v : Trace m) : Tick (Entry m q B W) :=
  let a := U.keep v
  let b := U.group v
  let mask := close q v
  let labels := U.tags v
  ⟨⟨a.value,b.value,mask.value,labels.value⟩,a.steps+b.steps+mask.steps+labels.steps+6⟩

theorem save_value (v : Trace m) : (U.save v).value = snapshot C v := by
  simp only [save,U.keep_value,U.group_value,close_value,tags_value]
  rfl

def saveCost (m q p : Nat) := p+p+closeBound m q (q+1)+tagCost q p+6

theorem save_steps (price : U.Within p) (v : Trace m) (len : v.log.length ≤ q+1)
    (views : ViewBound v.log (q+1)) : (U.save v).steps ≤ saveCost m q p :=
  Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (price.keep v len views)
    (price.group v len views)) (close_steps q v len views)) (U.tags_steps price v len views)) 6

def train (Y : Fin t → Trace m) : Tick (Fin t → Entry m q B W) :=
  Cost.Path.table fun j ↦ U.save (Y j)

theorem train_value (Y : Fin t → Trace m) :
    (U.train Y).value = fun j ↦ snapshot C (Y j) := by
  simp only [train,table_value,save_value]

def trainCost (m q t p : Nat) := fillBound t (saveCost m q p)

theorem train_steps (price : U.Within p) {Y : Fin t → Trace m}
    (ok : TraceCode.Sized q Y) : (U.train Y).steps ≤ trainCost m q t p :=
  table_steps fun j ↦ U.save_steps price _ (ok j).1 (ok j).2

theorem train_poly {m q t p : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (pt : PolyBound t) (pp : PolyBound p) :
    PolyBound (fun z ↦ trainCost (m z) (q z) (t z) (p z)) :=
  let rows := pq.add (PolyBound.const 1)
  let tags := fill_poly rows (((Slicer.price_poly pq).add pp).add (PolyBound.const 2))
  fill_poly pt ((((pp.add pp).add (close_poly pm pq rows)).add tags).add (PolyBound.const 6))

end Code

end Proofs.BeeKEM.Security.Live.Phase.Learning.Teach.Meter
