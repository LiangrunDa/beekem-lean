module

public import Proofs.BeeKEM.Security.CommonIntervalClipShared
public import Proofs.BeeKEM.Security.CommonCostAutoFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Auto.Shared

open Cost (Tick)
open Compile.Source (byBits byBits_within cache cache_poly)

section Finite

variable {P : Suite} {n m q L v : Nat} {X I : Type}

abbrev Store (q L : Nat) := Vector (Vector Bool (q+1)) L

def Rows.store (R : Rows q L) : Store q L :=
  Vector.ofFn fun j ↦ Vector.ofFn (R.entry j)

def read (T : Store q L) (key : Slot q → Tick (Slot q)) (r : Fin L) (i : Slot q) : Tick Bool :=
  let j := key i
  ⟨T[r.val][j.value.val], j.steps+4⟩

def Rows.source (R : Rows q L) (m : Nat) (key : Slot q → Tick (Slot q)) :
    Compile.Source (R.menu m (fun i ↦ (key i).value)) :=
  byBits (fun _ _ ↦ ⟨true,1⟩) (read R.store key) (fun _ _ ↦ rfl)
    (fun _ _ ↦ by simp only [read, store, Vector.getElem_ofFn, Fin.eta]; rfl)

theorem Rows.build (R : Rows q L) (m : Nat)
    {key : Slot q → Tick (Slot q)} (ok : ∀ i, (key i).steps ≤ v) :
    (R.source m key).Within (cache m q (v+4)) :=
  byBits_within _ _ _ _ (fun _ _ ↦ by dsimp; omega)
    (fun _ i ↦ Nat.add_le_add_right (ok i) 4)

structure Router (P : Suite) (n m q : Nat) (X I : Type) where
  mark : I → User m → Tick Bool
  load : I → Tick (Meter.Watch P n m X)
  label : X → Slot q → Tick (Slot q)

namespace Router

variable (B : Router P n m q X I)

structure Within (v : Nat) : Prop where
  mark : ∀ t a, (B.mark t a).steps ≤ v
  load : ∀ t, (B.load t).steps ≤ v
  watch : ∀ t, (B.load t).value.Within (q+1) v
  label : ∀ x i, (B.label x i).steps ≤ v

def keys (x : X) : Grouping.Labels q := fun i ↦ (B.label x i).value

def kit (R : Rows q L) : Meter.Kit P n m q L X I where
  mark := B.mark
  load := B.load
  menu := menus R B.keys m
  source := fun x ↦ R.source m (B.label x)

def steps (m q v : Nat) := v + cache m q (v+4)

theorem within (R : Rows q L) (ok : B.Within v) : (B.kit R).Within (steps m q v) := by
  have le : v ≤ steps m q v := Nat.le_add_right _ _
  refine ⟨fun t a ↦ (ok.mark t a).trans le, fun t ↦ (ok.load t).trans le, fun t ↦ ?_,
    fun x r ↦ (R.build m (ok.label x) r).trans (Nat.le_add_left _ _)⟩
  exact ⟨fun a ↦ ((ok.watch t).start a).trans le,
    fun _ _ h lt r ↦ ((ok.watch t).stop _ _ h lt r).trans le,
    fun _ _ h lt r go y ↦ ((ok.watch t).step _ _ h lt r go y).trans le⟩

end Router

end Finite

variable {P : Nat → Suite} {X I : Nat → Type} {bits m q L v a : Nat → Nat}

abbrev Sheets (q L : Nat → Nat) := ∀ z, Rows (q z) (L z)

abbrev Routers (P : Nat → Suite) (X I : Nat → Type) (bits m q : Nat → Nat) :=
  ∀ z : Nat, Nat → Router (P z) (bits z) (m z) (q z) (X z) (I z)

def Ready (B : Routers P X I bits m q) : Prop :=
  ∃ v, PolyBound v ∧ ∀ z k, 1 ≤ k → (B z k).Within (v z)

def kits (B : Routers P X I bits m q) (R : Sheets q L) : Meter.Kits P X I bits m q L :=
  fun z k ↦ (B z k).kit (R z)

def storage (q L : Nat → Nat) := fun z ↦ L z * (q z+1)

theorem storage_poly (pq : PolyBound q) (pl : PolyBound L) : PolyBound (storage q L) :=
  pl.mul (pq.add (PolyBound.const 1))

theorem fast (pm : PolyBound m) (pq : PolyBound q)
    {B : Routers P X I bits m q} (ok : Ready B) (R : Sheets q L) : Meter.Fast (kits B R) := by
  obtain ⟨_,pv,cheap⟩ := ok
  exact ⟨_,pv.add (cache_poly pm pq (pv.add (PolyBound.const 4))),
    fun z k hk ↦ (B z k).within (R z) (cheap z k hk)⟩

theorem common (pq : PolyBound q) (pa : PolyBound a) (pos : ∀ z, 0 < a z) :
    ∃ R : Sheets q (Compact.width q a), PolyBound (storage q (Compact.width q a)) ∧
      ∀ z, Enough (a z) (R z) := by
  choose R ok using fun z ↦ universal (q z) (pos z)
  exact ⟨R,storage_poly pq (Compact.width_poly pq pa),ok⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Auto.Shared
