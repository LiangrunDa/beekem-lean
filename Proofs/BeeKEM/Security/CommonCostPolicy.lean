module

public import Proofs.BeeKEM.Security.CommonCostFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Compile

open IdealSecret
open Lottery (Short RawPolicy FlexPolicy)
open Meter.Actor (DerivedCode originals tagged)
open _root_.Proofs.BeeKEM.Security.Wave (Observers)

variable {P : Nat → Suite} {bits m q h L M p : Nat → Nat} {σ : Nat → Type}
    {J : Series m q L M} (V : Engine J) (hh : ∀ z, 0 < h z)
    (e : ∀ z, (P z).SK ↪ Bits (bits z)) (enc : ∀ z, (P z).DK → Bits (bits z))
    (fill : ∀ z, (P z).SK) (A : Meter.Actor.Original P bits m σ) (B : DerivedCode P bits m q σ)
    (pad : ∀ z, Bits (bits z))

structure Budget (h : Nat → Nat) : Prop where
  users : PolyBound m
  queries : PolyBound q
  depth : PolyBound h
  seeds : Short L
  address : Short (fun z ↦ L z * budget q z)
  price : ∃ c, PolyBound c ∧ Engine.Bounded V c

theorem budget_of_bounds (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (pl : Short L) (pp : PolyBound p) (cost : Engine.Bounded V p) : Budget V h :=
  ⟨pm,pq,ph,pl,pl.mul (pq.add (PolyBound.const 1)).clog_two,_,pp,cost⟩

namespace Original

variable (X : RawPolicy P bits m σ)

def Admitted (h : Nat → Nat) (R : (∀ z, 0 < h z) → (∀ z, (P z).SK ↪ Bits (bits z)) →
    (∀ z, (P z).SK) → Meter.Actor.Original P bits m σ → (∀ z, Bits (bits z)) → Prop) : Prop :=
  Budget V h ∧ ∃ hh e fill A pad, X.base e fill pad ∧ RawPolicy.Allowed X q A ∧ R hh e fill A pad

def Key (h : Nat → Nat) (a : Oracle.OneKey.Programs P
    (Raw.Random P (Plain.Tapes P bits m q h) bits h (sizes m q h))) : Prop :=
  Admitted V X h fun hh e fill A pad ↦
    a = Oracle.OneKey.programs (Direct.left (rawPlans J hh e fill (originals q A) pad))
      (sizes m q h) ∧ OneTimed (Engine.rawDevices V hh e fill A pad) X.unit

def Cipher (h : Nat → Nat) (a : Oracle.Single.Programs P
    (Raw.Random P (Plain.Tapes P bits m q h) bits h (sizes m q h))) : Prop :=
  Admitted V X h fun hh e fill A pad ↦
    a = Oracle.Single.programs (Direct.right (rawPlans J hh e fill (originals q A) pad))
      (sizes m q h) ∧ SingleTimed (Engine.rawDevices V hh e fill A pad) X.unit

def Output (h : Nat → Nat) (a : Observers P bits
    (Raw.PublicSide P (Plain.Tapes P bits m q h) bits h (sizes m q h))) : Prop :=
  Admitted V X h fun hh e fill A pad ↦
    a = Direct.terminal (rawPlans J hh e fill (originals q A) pad) ∧
      OutputTimed (Engine.rawDevices V hh e fill A pad) X.unit

theorem permits (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h) (pl : Short L)
    (pp : PolyBound p) (cost : Engine.Bounded V p)
    (base : X.base e fill pad) (actor : RawPolicy.Allowed X q A) :
    let D := rawPlans J hh e fill (originals q A) pad
    Key V X h (Oracle.OneKey.programs (Direct.left D) (sizes m q h)) ∧
      Cipher V X h (Oracle.Single.programs (Direct.right D) (sizes m q h)) ∧
      Output V X h (Direct.terminal D) := by
  obtain ⟨u,pu,price⟩ := actor.2
  have plan := budget_of_bounds V pm pq ph pl pp cost
  obtain ⟨l,r,o⟩ := timed ph (sizes_poly pm pq ph) (Engine.cost_poly pm pq ph pp pu)
    X.poly (Engine.raw_bounded V hh e fill A pad cost price)
  exact ⟨⟨plan,hh,e,fill,A,pad,base,actor,rfl,l⟩, ⟨plan,hh,e,fill,A,pad,base,actor,rfl,r⟩,
    ⟨plan,hh,e,fill,A,pad,base,actor,rfl,o⟩⟩

end Original

namespace TaggedCost

variable (X : FlexPolicy P bits m q σ)

def Admitted (h : Nat → Nat) (R : (∀ z, 0 < h z) → (∀ z, (P z).DK → Bits (bits z)) →
    (∀ z, (P z).SK) → DerivedCode P bits m q σ → (∀ z, Bits (bits z)) → Prop) : Prop :=
  Budget V h ∧ ∃ hh enc fill B pad, X.base enc fill pad ∧ FlexPolicy.Allowed X B ∧ R hh enc fill B pad

def Key (h : Nat → Nat) (a : Oracle.OneKey.Programs P
    (Flex.Random P (Plain.Tapes P bits m q h) bits h (sizes m q h))) : Prop :=
  Admitted V X h fun hh enc fill B pad ↦
    a = Oracle.OneKey.programs (Flex.left (flexPlans J hh enc fill (tagged B) pad))
      (fun z ↦ sizes m q h z+1) ∧ OneTimed (Engine.flexDevices V hh enc fill B pad) X.unit

def Cipher (h : Nat → Nat) (a : Oracle.Single.Programs P
    (Flex.Random P (Plain.Tapes P bits m q h) bits h (sizes m q h))) : Prop :=
  Admitted V X h fun hh enc fill B pad ↦
    a = Oracle.Single.programs (Flex.right (flexPlans J hh enc fill (tagged B) pad))
      (sizes m q h) ∧ SingleTimed (Engine.flexDevices V hh enc fill B pad) X.unit

theorem permits (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h) (pl : Short L)
    (pp : PolyBound p) (cost : Engine.Bounded V p)
    (base : X.base enc fill pad) (actor : FlexPolicy.Allowed X B) :
    let D := flexPlans J hh enc fill (tagged B) pad
    Key V X h (Oracle.OneKey.programs (Flex.left D) (fun z ↦ sizes m q h z + 1)) ∧
      Cipher V X h (Oracle.Single.programs (Flex.right D) (sizes m q h)) := by
  obtain ⟨u,pu,price⟩ := actor.2
  have plan := budget_of_bounds V pm pq ph pl pp cost
  obtain ⟨l,r⟩ := timed ph (sizes_poly pm pq ph) (Engine.cost_poly pm pq ph pp pu)
    X.poly (Engine.flex_bounded V hh enc fill B pad cost price)
  exact ⟨⟨plan,hh,enc,fill,B,pad,base,actor,rfl,l⟩,
    ⟨plan,hh,enc,fill,B,pad,base,actor,rfl,r⟩⟩

end TaggedCost

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Compile
