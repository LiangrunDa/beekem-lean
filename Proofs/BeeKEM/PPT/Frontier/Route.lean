module

public import Proofs.BeeKEM.PPT.Frontier.Fields
public import Proofs.BeeKEM.PPT.Frontier.Select
public import Proofs.BeeKEM.PPT.Frontier.Sessions

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM
open ComputableInPolyTime
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open _root_.Proofs.BeeKEM.Security.Batch (Public Pair)
open IdealSecret (Bits)
variable {A : Type} {enc : A ↪ Word}
variable {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits} {W : Wire P}

open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Flex.Machine (Address Target target answer)
open Phase.Private Phase.Private.Window

abbrev Observation := ((Nat × Nat) × (Nat × Bool)) × Word
def encoding := encProd (encProd (encProd encUnary encUnary) (encProd encNat encBool)) encBits
abbrev Observer := Observation → Bool

def Time (f : Observer) : Prop := ComputableInPolyTime f encoding encBool

abbrev Expand := Nat → Nat → Word → Word → Word
abbrev MakePair := Nat → Nat → Word → Word × Word

def Expands (f : Expand) : Prop :=
  ComputableInPolyTime (fun x ↦ f x.1.1.1 x.1.1.2 x.1.2 x.2)
    (encProd (encProd (encProd encUnary encUnary) encBits) encBits) encBits

def Chooses (f : MakePair) : Prop :=
  ComputableInPolyTime (fun x ↦ f x.1.1 x.1.2 x.2)
    (encProd (encProd encUnary encUnary) encBits) (encProd encBits encBits)

def route (Q h : Nat → Nat) (g : Expand) (f : Observer) : Step := fun x ↦
  let sel := selectLayer Q h (x.1.1.1,left x.2)
  if sel.1 then
    let v := g x.1.1.1 sel.2.2.2 x.1.2 (right x.2)
    Flex.Machine.answer sel.2.2.1 (f ((x.1.1,sel.2.1,sel.2.2.1),v))
  else false

def choose (S : Setup P bits) (Q h : Nat → Nat) (g : MakePair) : First := fun x ↦
  let sel := selectLayer Q h (x.1.1,left x.2)
  if sel.1 then g x.1.1 sel.2.2.2 (right x.2)
  else (message S x.1.1 (S.fill x.1.1),message S x.1.1 (S.fill x.1.1))

variable {Q h : Nat → Nat} {g : Expand} {f : Observer} {u : MakePair}

theorem route_time (pos : ComputableInPolyTime Q encUnary encNat)
    (ht : ComputableInPolyTime h encUnary encUnary) (hg : Expands g) (hf : Time f) :
    StepTime (route Q h g f) := by
  let ps := encProd encUnary encUnary
  let part := encProd ps encBits
  have a := ComputableInPolyTime.fst part encBits
  have l := ComputableInPolyTime.snd part encBits
  have params := (ComputableInPolyTime.fst ps encBits).comp a
  have z := (ComputableInPolyTime.fst encUnary encUnary).comp params
  have sel := (selectLayer_time pos ht).comp (z.prod (left_time l))
  have index := sel.snd'.fst'
  have branch := sel.snd'.snd'.fst'
  have i := sel.snd'.snd'.snd'
  have ext := (ComputableInPolyTime.snd ps encBits).comp a
  unfold Expands at hg
  have v := hg.comp (((z.prod i).prod ext).prod (right_time l))
  unfold Time encoding at hf
  have flag := hf.comp ((params.prod (index.prod branch)).prod v)
  exact sel.fst'.ite (branch.ite flag (bool_not.comp flag)) (.const false)

theorem choose_time (pos : ComputableInPolyTime Q encUnary encNat)
    (p : Inputs S W m q r) (hu : Chooses u) :
    FirstTime (choose S Q (Varying.height q) u) := by
  let ps := encProd encUnary encUnary
  have a := ComputableInPolyTime.fst ps encBits
  have l := ComputableInPolyTime.snd ps encBits
  have z := (ComputableInPolyTime.fst encUnary encUnary).comp a
  have sel := (selectLayer_time pos p.size.height).comp (z.prod (left_time l))
  have i := sel.snd'.snd'.snd'
  unfold Chooses at hu
  have pad := (pad_time p.size p.good).comp z
  exact sel.fst'.ite (hu.comp ((z.prod i).prod (right_time l))) (pad.prod pad)

def address (a : Address) : Word := pair (encNat a.1) (encNat a.2)

variable {z k : Nat} {a : Address} {t : Target (Q z) (h z)}

theorem route_yes (hit : target (Q z) (h z) a = some t) (f : Observer) (g : Expand)
    (k : Nat) (e s : Word) :
    route Q h g f (((z,k),e),pair (address a) s) =
      Flex.Machine.answer t.branch (f (((z,k),t.index.val,t.branch),g z t.layer.val e s)) := by
  simp only [route,left_pair,right_pair]
  rw [show address a = frame (encNat a.1,encNat a.2) from rfl,selectLayer_some hit]
  rfl

theorem route_no (hit : target (Q z) (h z) a = none) (f : Observer) (g : Expand)
    (k : Nat) (e s : Word) :
    route Q h g f (((z,k),e),pair (address a) s) = false := by
  rw [route]
  simp only [left_pair]
  rw [show address a = frame (encNat a.1,encNat a.2) from rfl,selectLayer_none hit]
  rfl

theorem choose_yes (hit : target (Q z) (h z) a = some t) (S : Setup P bits) (u : MakePair)
    (k : Nat) (s : Word) :
    choose S Q h u ((z,k),pair (address a) s) = u z t.layer.val s := by
  simp only [choose,left_pair,right_pair]
  rw [show address a = frame (encNat a.1,encNat a.2) from rfl,selectLayer_some hit]
  rfl

theorem choose_no (hit : target (Q z) (h z) a = none) (S : Setup P bits) (u : MakePair)
    (k : Nat) (s : Word) :
    choose S Q h u ((z,k),pair (address a) s) = (message S z (S.fill z),message S z (S.fill z)) := by
  simp only [choose,left_pair]
  rw [show address a = frame (encNat a.1,encNat a.2) from rfl,selectLayer_none hit]
  rfl

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
