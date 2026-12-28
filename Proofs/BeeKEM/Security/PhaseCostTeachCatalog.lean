module

public import Proofs.BeeKEM.Security.PhaseCostTeachIdentity
public import Proofs.BeeKEM.Security.PhaseLearningClosureTransfer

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

open Pack (Feature)
open Pack.Feature (Program)

structure Catalog (m q B W : Nat → Nat) where
  group : ∀ z, Grouping (m z) (q z) (B z)
  field : ∀ z, Feature (m z) (q z) (W z)
  program : ∀ z, Program (field z)

namespace Catalog

variable {m q B W : Nat → Nat} (C : Catalog m q B W)

def plans (bits N : Nat → Nat) : Plans bits m q N B W :=
  fun z _ _ ↦ (C.group z).plan (C.field z)

def codes (bits N : Nat → Nat) : Codes (C.plans bits N) :=
  fun z _ _ ↦ ⟨(C.group z).code (C.program z),2⟩

theorem stable (bits N : Nat → Nat) (z k : Nat) (d : Seeds bits q N z) :
    (C.plans bits N z k d).Stable := (C.group z).stable_plan (C.field z)

theorem fixed (bits N : Nat → Nat) (z k : Nat) (d : Seeds bits q N z) :
    Closure.Fixed (C.plans bits N z k d) := Closure.fixed_of_stable (C.stable bits N z k d)

def Ready : Prop :=
  ∃ p u, PolyBound p ∧ PolyBound u ∧
    (∀ z, (C.group z).Within (p z)) ∧ (∀ z, (C.program z).Within (u z))

theorem fast (bits N : Nat → Nat) (ready : C.Ready) : Fast (C.codes bits N) := by
  obtain ⟨p,u,pp,pu,a,b⟩ := ready
  refine ⟨_,(((pp.add pu).add (PolyBound.const 1)).add (PolyBound.const 2)),?_⟩
  intro z k _ d
  refine ⟨Nat.le_add_left _ _,?_⟩
  have r := Grouping.code_within (a z) (b z)
  exact ⟨fun i xs l v ↦ (r.field i xs l v).trans (Nat.le_add_right _ _),
    fun x l v ↦ (r.keep x l v).trans (Nat.le_add_right _ _),
    fun x l v ↦ (r.group x l v).trans (Nat.le_add_right _ _)⟩

def single (F : ∀ z, Feature (m z) (q z) (W z)) (D : ∀ z, Program (F z)) :
    Catalog m q (fun _ ↦ 1) W :=
  ⟨fun z ↦ Group.one (m z) (q z),F,D⟩

theorem single_ready {F : ∀ z, Feature (m z) (q z) (W z)} {D : ∀ z, Program (F z)}
    {p : Nat → Nat} (pp : PolyBound p) (ok : ∀ z, (D z).Within (p z)) :
    (single F D).Ready := ⟨_,_,PolyBound.const 1,pp,fun z ↦ Group.one_within (m z) (q z),ok⟩

def constant (m q : Nat → Nat) : Catalog m q (fun _ ↦ 1) (fun _ ↦ 1) :=
  single (fun _ ↦ ⟨fun _ _ ↦ 0⟩) fun _ ↦ ⟨fun _ _ ↦ ⟨0,1⟩,fun _ _ ↦ rfl⟩

theorem constant_ready (m q : Nat → Nat) : (constant m q).Ready :=
  single_ready (PolyBound.const 1) (fun _ _ _ _ _ ↦ le_rfl)

def author (m q : Nat → Nat) : Catalog m q (fun _ ↦ 1) (fun z ↦ m z+2) :=
  single (fun z ↦ Feature.author (m z) (q z)) fun z ↦ Feature.authorProgram (m z) (q z)

theorem author_ready (m : Nat → Nat) (pq : PolyBound q) : (author m q).Ready :=
  single_ready (((PolyBound.const 5).mul (pq.add (PolyBound.const 1))).add
    (PolyBound.const 7)) (fun z ↦ Feature.author_within (m z) (q z))

def recovery (m q : Nat → Nat) :
    Catalog m q (fun _ ↦ 1) (fun z ↦ Feature.Recovery.width (m z) (q z)) :=
  single (fun z ↦ Feature.Recovery.feature (m z) (q z)) fun z ↦ Feature.Recovery.program (m z) (q z)

theorem recovery_ready (m : Nat → Nat) (pq : PolyBound q) : (recovery m q).Ready :=
  single_ready (Feature.Recovery.price_poly pq) (fun z ↦ Feature.Recovery.within (m z) (q z))

def regroup {b : Nat → Nat} (G : ∀ z, Grouping (m z) (q z) (b z)) : Catalog m q b W :=
  ⟨G,C.field,C.program⟩

theorem regroup_ready {b : Nat → Nat} (G : ∀ z, Grouping (m z) (q z) (b z))
    {p : Nat → Nat} (ready : C.Ready) (pp : PolyBound p)
    (price : ∀ z, (G z).Within (p z)) : (C.regroup G).Ready := by
  obtain ⟨_,_,_,pu,_,h⟩ := ready
  exact ⟨_,_,pp,pu,price,h⟩

def requester : Catalog m q (fun z ↦ m z+2) W :=
  C.regroup fun z ↦ Group.requester (m z) (q z)

theorem requester_ready (ready : C.Ready) (pq : PolyBound q) : C.requester.Ready :=
  C.regroup_ready _ ready
    ((Cost.scan_poly (pq.add (PolyBound.const 1)) (PolyBound.const 2)).add (PolyBound.const 4))
    (fun z ↦ Group.requester_within (m z) (q z))

def targetRow : Catalog m q (fun z ↦ q z+2) W :=
  C.regroup fun z ↦ Group.targetRow (m z) (q z)

theorem targetRow_ready (ready : C.Ready) (pq : PolyBound q) : C.targetRow.Ready :=
  C.regroup_ready _ ready ((Group.locate_poly pq).add (PolyBound.const 2))
    (fun z ↦ Group.targetRow_within (m z) (q z))

def firstFeature : Catalog m q (fun z ↦ W z+1) W :=
  C.regroup fun z ↦ Group.firstFeature (C.program z)

theorem firstFeature_ready (ready : C.Ready) (pq : PolyBound q) : C.firstFeature.Ready := by
  obtain ⟨p,u,pp,pu,a,b⟩ := ready
  have init := ((Group.locate_poly pq).add (Slicer.price_poly pq)).add pu
  exact ⟨_,_,init.add (PolyBound.const 5),pu,fun z ↦ Group.firstFeature_within (b z),b⟩

def flags {c : Nat → Nat} (users : ∀ z, Vector (User (m z)) (c z)) :
    Catalog m q (fun z ↦ 2^c z) W :=
  C.regroup fun z ↦ Group.flags (q z) (users z)

theorem flags_ready {c : Nat → Nat} (users : ∀ z, Vector (User (m z)) (c z))
    (ready : C.Ready) (pm : PolyBound m) (pq : PolyBound q) (pc : PolyBound c) :
    (C.flags users).Ready :=
  C.regroup_ready _ ready (Group.flags_poly pm pq pc)
    (fun z ↦ Group.flags_within (q z) (users z))

def product {b w : Nat → Nat} (D : Catalog m q b w) : Catalog m q (fun z ↦ B z*b z) W :=
  C.regroup fun z ↦ Group.product (C.group z) (D.group z)

theorem product_ready {b w : Nat → Nat} (D : Catalog m q b w)
    (left : C.Ready) (right : D.Ready) : (C.product D).Ready := by
  obtain ⟨p,u,pp,pu,a,b⟩ := left
  obtain ⟨r,_,pr,_,e,_⟩ := right
  exact ⟨_,_,(pp.add pr).add (PolyBound.const 6),pu,fun z ↦ Group.product_within (a z) (e z),b⟩

end Catalog

end Proofs.BeeKEM.Security.Live.Phase.Learning.Teach.Meter
