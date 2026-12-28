module

public import Proofs.BeeKEM.Security.CommonPackCostKeyedTree
public import Proofs.BeeKEM.Security.CommonPackCostKeyedPick
public import Proofs.BeeKEM.Security.CommonPackCostBlock

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Keyed.Meter

open IdealSecret
open Cost (Tick ViewBound)
open Neighborhood (Coord)
open Select.Meter (Actor)
open Select.Meter.Actor (Code Tagged select fixed fixed_fits)
open Compile (Program Checker)

open Route.Meter (Dispatch)
open Pack.Meter (UnitCode)

abbrev Initial (α : Type) {m : Nat} (u : User m) := α ⊕ {a : User m // a < u}

abbrev Earlier (α : Type) (m h : Nat) {q : Nat} (i : Slot q) :=
  α ⊕ User m ⊕ ({j : Slot q // j < i} × Fin h)

structure Directory (α : Type) (m q h B s : Nat) where
  initial : Panel (Initial α (m := m)) B s
  publish : Panel (Earlier α m h (q := q)) B s

namespace Directory

variable {P : Suite} {α : Type} {m q h B s p : Nat} (C : Directory α m q h B s)
    (t : α → P.PK) {D : Block m q B} (V : UnitCode D)

def policy (P : Suite) (D : Block m q B) (t : α → P.PK) : Policy P m q h B where
  pos := D.pos
  slice := D.slice
  causal := D.causal
  use := D.use
  initial i u keys := Action.value (D.table.initial i u)
    (Panel.decide C.initial i u (Sum.elim t keys))
  read i j keys prior xs := Action.value (D.table.read i j xs)
    (Panel.decide C.publish i j (Sum.elim t (Sum.elim keys (Function.uncurry prior))))

def routine (P : Suite) (V : UnitCode D) (t : α → P.PK) : Routine (C.policy P D t) where
  slice := V.slice
  use := V.use
  initial i u keys := Panel.run C.initial i u (Sum.elim t keys) (fun _ ↦ V.table.initial i u)
  read i j keys prior xs :=
    Panel.run C.publish i j (Sum.elim t (Sum.elim keys (Function.uncurry prior)))
      (fun _ ↦ V.table.read i j xs)
  initial_value i u keys := by simp only [Panel.run_value,V.table.initial_value,policy]
  read_value i j keys prior xs := by simp only [Panel.run_value,V.table.read_value,policy]

structure OnBranch (P : Suite) (V : UnitCode D) (t : α → P.PK) (p : Nat) : Prop where
  slice : V.slice.Within p
  use : V.use.Within p
  initial : ∀ i u keys, Panel.decide C.initial i u (Sum.elim t keys) = .consult →
    (V.table.initial i u).steps ≤ p
  read : ∀ i j keys prior xs, xs.length ≤ q+1 → ViewBound xs (q+1) →
    Panel.decide C.publish i j (Sum.elim t (Sum.elim keys (Function.uncurry prior))) = .consult →
      (V.table.read i j xs).steps ≤ p

theorem onBranch (ok : V.Within p) : C.OnBranch P V t p :=
  ⟨ok.slice,ok.use,fun i u _ _ ↦ ok.table.initial i u,
    fun i j _ _ xs len views _ ↦ ok.table.read i j xs len views⟩

theorem routine_within (ok : C.OnBranch P V t p) :
    (C.routine P V t).Within (Panel.price s p) := by
  have le : p ≤ Panel.price s p := by unfold Panel.price; omega
  exact ⟨fun j xs len views ↦ (ok.slice j xs len views).trans le,
    fun u c ↦ (ok.use u c).trans le,
    fun i u keys ↦ Panel.run_steps _ _ _ _ _ (ok.initial i u keys),
    fun i j keys prev xs len views ↦ Panel.run_steps _ _ _ _ _ (ok.read i j keys prev xs len views)⟩

theorem plain_within (C : Directory Empty m q h B s) (P : Suite) (ok : V.Within p) :
    (C.routine P V Empty.elim).Within (Panel.price s p) :=
  C.routine_within _ _ (C.onBranch _ _ ok)

def builder (C : Directory (Slot q) m q h B s) (P : Suite) (V : UnitCode D) :
    Builder (C.policy P D) := fun a ↦ ⟨C.routine P V a,2⟩

theorem builder_within (C : Directory (Slot q) m q h B s) (P : Suite)
    (ok : ∀ a, C.OnBranch P V a p) :
    Builder.Within (C.builder P V) (Panel.price s p) :=
  fun a ↦ ⟨by change 2 ≤ Panel.price s p; unfold Panel.price; omega,
    C.routine_within _ _ (ok a)⟩

theorem tagged_within (C : Directory (Slot q) m q h B s) (P : Suite)
    (ok : V.Within p) :
    Builder.Within (C.builder P V) (Panel.price s p) :=
  C.builder_within V P (fun a ↦ C.onBranch a V ok)

theorem advice :
    (∑ i, ∑ a, ((C.initial.get i).get a).2.val.nodes) +
    (∑ i, ∑ j, ((C.publish.get i).get j).2.val.nodes) ≤
      B*((m+1)*s) + B*((q+1)*s) :=
  Nat.add_le_add (Panel.size C.initial) (Panel.size C.publish)

theorem advice_poly {m q B s : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (pB : PolyBound B) (ps : PolyBound s) :
    PolyBound (fun z ↦ B z*((m z+1)*s z)+B z*((q z+1)*s z)) :=
  (pB.mul ((pm.add (PolyBound.const 1)).mul ps)).add (pB.mul ((pq.add (PolyBound.const 1)).mul ps))

end Directory

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Keyed.Meter
