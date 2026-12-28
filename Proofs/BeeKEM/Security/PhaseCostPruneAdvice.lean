module

public import Proofs.BeeKEM.Security.PhaseLearningPruneAdviceBound
public import Proofs.BeeKEM.Security.PhaseCostByKeyPermit
public import Proofs.BeeKEM.Security.PhaseTrafficGuardCost

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Advice.Meter

open IdealSecret Wide Wide.Select Wide.Select.Common
open Wide.Select.Meter (Actor)
open Wide.Select.Common.Pack.Keyed (Policy)
open Wide.Select.Common.Pack.Keyed.Meter (Routine Builder)
open Pack (Feature Online)
open Pack.Meter (Slicer)
open Cost (Tick)
open Wide.Select.Meter.Actor (DerivedCode originals RawPrice FlexPrice)
open Phase.Auto (Cuts)
open Grouped.Meter (Schedules Timely)

section Literal

variable {n m q N B W p : Nat}

def cell (v : Vector Bool (Teach.capacity m q B W)) (i : Fin B)
    (c : Feature.Cell m q W) : Bool :=
  v[(address m q B W (i,c)).val]

def stored (a : Note n m q N B W) : Pack.Meter.Routine (BatchFit.decode (Advice.read a)) :=
  let v := Vector.ofFn a.2
  { initial := fun i u ↦ ⟨cell v i (.inl u),12⟩
    read := fun i s xs ↦
      ⟨match Feature.unpack W xs with
        | some z => cell v i (.inr (s,z))
        | none => false,16⟩
    initial_value := by
      intro i u
      simp only [cell,v,Vector.getElem_ofFn]
      rfl
    read_value := by
      intro i s xs
      simp only [cell,v,Vector.getElem_ofFn]
      rfl }

theorem stored_within (a : Note n m q N B W) (p : Nat) : (stored a).Within (p+16) :=
  ⟨fun _ _ ↦ (by decide : 12 ≤ 16).trans (Nat.le_add_left _ _),
    fun _ _ _ _ _ ↦ Nat.le_add_left _ _⟩

variable (P : Suite) (h : Nat) (pos : 0 < B) {F : Feature m q W}
    (V : Feature.Program F) (a : Note n m q N B W)

def online : Routine (install P h pos F (BatchFit.decode (Advice.read a))) where
  slice := Slicer.through
  use := Compile.unrestricted m
  initial i u _ := (Traffic.Guard.routine (stored a) V).initial i u
  read i s _ _ xs := (Traffic.Guard.routine (stored a) V).read i s xs
  initial_value i u _ := (Traffic.Guard.routine (stored a) V).initial_value i u
  read_value i s _ _ xs := (Traffic.Guard.routine (stored a) V).read_value i s xs

def price (n m q N B W p : Nat) :=
  p + 3 * Advice.length n m q N B W + 8 +
    (Slicer.price q + 1 + Traffic.Guard.price m q (p+16))

theorem online_within (fast : V.Within p) :
    (online P h pos V a).Within (price n m q N B W p) := by
  have simple : V.Within (p+16) := fun s xs l v ↦ (fast s xs l v).trans (Nat.le_add_right _ _)
  have fit := Traffic.Guard.within (stored a) V (stored_within a p) simple
  exact ⟨fun s xs l v ↦ (Slicer.through_within s xs l v).trans
      (((Nat.le_add_right _ 1).trans (Nat.le_add_right _ _)).trans (Nat.le_add_left _ _)),
    fun _ _ ↦ ((Nat.le_add_left 1 _).trans (Nat.le_add_right _ _)).trans (Nat.le_add_left _ _),
    fun i u _ ↦ (fit.initial i u).trans ((Nat.le_add_left _ _).trans (Nat.le_add_left _ _)),
    fun i s _ _ xs l v ↦ (fit.read i s xs l v).trans
      ((Nat.le_add_left _ _).trans (Nat.le_add_left _ _))⟩

end Literal

variable {bits m q N B W p : Nat → Nat} {F : Fields bits m q N W}
    (V : Programs F) (pos : ∀ z, 0 < B z) (a : Notes bits m q N B W)
    (z k : Nat) (P : Suite) (h : Nat)

def assemble : Tick (Routine (policy F pos z k (a z) P h)) :=
  let g := V z k (a z).1
  ⟨online P h (pos z) g.value (a z),
    g.steps+3*Advice.length (bits z) (m z) (q z) (N z) (B z) (W z)+8⟩

def lift : Tick (Builder (fun _ ↦ policy F pos z k (a z) P h)) :=
  let d := assemble V pos a z k P h
  ⟨Builder.constant d.value,d.steps⟩

def toll (bits m q N B W p : Nat → Nat) := fun z ↦
  price (bits z) (m z) (q z) (N z) (B z) (W z) (p z)

theorem load_steps (le : (V z k (a z).1).steps ≤ p z) :
    (assemble V pos a z k P h).steps ≤ toll bits m q N B W p z :=
  (Nat.add_le_add_right (Nat.add_le_add_right le _) _).trans (Nat.le_add_right _ _)

theorem toll_poly (pn : PolyBound bits) (pm : PolyBound m) (pq : PolyBound q)
    (pN : PolyBound N) (pB : PolyBound B) (pW : PolyBound W) (pp : PolyBound p) :
    PolyBound (toll bits m q N B W p) :=
  let words := length_poly pn pm pq pN pB pW
  let install := (pp.add ((PolyBound.const 3).mul words)).add (PolyBound.const 8)
  let read := ((Slicer.price_poly pq).add (PolyBound.const 1)).add
    (Traffic.Guard.price_poly pm pq (pp.add (PolyBound.const 16)))
  install.add read

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Advice.Meter
