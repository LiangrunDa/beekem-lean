module

public import Proofs.BeeKEM.PPT.Frontier.LayerIndex
public import Proofs.BeeKEM.Security.SelectLevelsThrough
public import Proofs.BeeKEM.Security.SelectLevelsAlone

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Layers

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Select.Meter (Actor)
open IdealSecret (Bits)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {σ : Nat → Type}

variable {S : Setup P bits} {W : Wire P}

abbrev Fixed (m q : Nat → Nat) := ∀ z, Wide.Slot (q z) → Levels.Profile (m z) (q z)

def Deep (R : Fixed m q) := ∀ z i, Varying.height q z ≤ (R z i).keep i

def static (r : Nat → Nat) (R : Fixed m q) (d : Deep R) :
    Plans m q (Varying.height q) (fun _ ↦ 1) r :=
  fun z _ ↦ {
    groups _ i := ⟨fun _ _ ↦ 0, fun _ ↦ R z i⟩
    classify _ _ := ⟨fun _ _ ↦ ⟨0,1⟩, fun _ _ ↦ rfl⟩
    deep _ i _ := d z i
  }

def static_printed (p : Inputs S W m q r) {R : Fixed m q} (d : Deep R)
    (initial : (Nat × Nat) × Nat → Bool) (keep : (Nat × Nat) × Nat → Nat)
    (hi : ComputableInPolyTime initial (encProd (encProd encUnary encUnary) encUnary) encBool)
    (hk : ComputableInPolyTime keep (encProd (encProd encUnary encUnary) encUnary) encUnary)
    (first : ∀ z i (x : User (m z)), initial ((z,i.val),x.val) = (R z i).initial x)
    (depth : ∀ z i (j : Wide.Slot (q z)), keep ((z,i.val),j.val) = (R z i).keep j) :
    Printed (static r R d) where
  rows := .const 1
  entry x :=
    let z := x.1.1.1.1
    let atRow := (z,x.1.2)
    let n := q z + 1
    ((bitTab (m z + 1) (fun y ↦ initial (atRow,y)),
      bitTab n (fun j ↦ decide (0 < keep (atRow,j)))),
      tab n (fun j ↦ unaryWord (keep (atRow,j))))
  fast := by
    let input := encProd cardEncoding encUnary
    have c := ComputableInPolyTime.fst cardEncoding encUnary
    have z := c.fst'.fst'.fst'
    have head := ComputableInPolyTime.fst input encUnary
    have arg := ((z.prod c.snd').comp head).prod (ComputableInPolyTime.snd input encUnary)
    have users := unary_add' (p.size.members.comp z) (.const 1)
    have n := unary_add' (p.size.queries.comp z) (.const 1)
    have level := hk.comp arg
    exact ((bitTab_time users (hi.comp arg)).prod
      (bitTab_time n (unary_lt' (.const 0) level))).prod (tab_time n (unaryWord_time level))
  correct t _ := by
    refine Prod.ext (Prod.ext (bitTab_value (first t.z t.i)) (bitTab_value ?_)) (tab_eq ?_)
    · intro j
      exact congrArg (fun a ↦ decide (0 < a)) (depth t.z t.i j)
    · intro j
      exact congrArg unaryWord (depth t.z t.i j)
  pick _ := 0
  time := .const 0
  value _ _ _ := rfl

def through (m q : Nat → Nat) : Fixed m q :=
  fun z i ↦ Levels.Profile.through (m z) (Varying.height q z) i

def only (m q : Nat → Nat) : Fixed m q :=
  fun z i ↦ Levels.Profile.only (m z) (Varying.height q z) i

theorem through_deep (m q : Nat → Nat) : Deep (through m q) := by
  intro z i
  simp [through, Levels.Profile.through]

theorem only_deep (m q : Nat → Nat) : Deep (only m q) := by
  intro z i
  simp [only, Levels.Profile.only]

def through_printed (p : Inputs S W m q r) :
    Printed (static r (through m q) (through_deep m q)) := by
  refine static_printed p _ (fun _ ↦ true)
    (fun x ↦ if x.2 ≤ x.1.2 then Varying.height q x.1.1 else 0) (.const true) ?_
    (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
  have c := ComputableInPolyTime.fst (encProd encUnary encUnary) encUnary
  have j := ComputableInPolyTime.snd (encProd encUnary encUnary) encUnary
  exact (unary_le' j c.snd').ite_decide (p.size.height.comp c.fst') (.const 0)

def only_printed (p : Inputs S W m q r) :
    Printed (static r (only m q) (only_deep m q)) := by
  refine static_printed p _ (fun _ ↦ false)
    (fun x ↦ if x.2 = x.1.2 then Varying.height q x.1.1 else 0) (.const false) ?_
    (fun _ _ _ ↦ rfl) ?_
  · have c := ComputableInPolyTime.fst (encProd encUnary encUnary) encUnary
    have j := ComputableInPolyTime.snd (encProd encUnary encUnary) encUnary
    exact (j.decide_eq' c.snd').ite_decide (p.size.height.comp c.fst') (.const 0)
  · intro z i j
    simp [only, Levels.Profile.only, Fin.ext_iff]

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Layers
