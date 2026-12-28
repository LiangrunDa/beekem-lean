module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPoliciesFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (Program Programs clipped clipped_le clipped_pos)
open Levels.Online
open Phase.Learning.Meter (Generator)

variable (G : Work m q L) (C : Judges G) (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (d : Target.Selectors m q) (T : Phase.Private.Tagged P bits m q σ (fun _ ↦ 0))
    (A : Phase.Private.Original P bits m σ (fun _ ↦ 0))

local notation "N" => sizes m q h
local notation "R" => sites L d

def location (z k : Nat) := Online.Adaptive.places (G z k) (d z).2.2.1

def flexDevice (z k : Nat) :=
  Online.Adaptive.flexViews (G z k) (C z k) (hh z) (S.enc z) (S.fill z) k (fix T 0 z)
    (S.pad z) (d z).2.2.1

def rawDevice (z k : Nat) :=
  Online.Adaptive.rawViews (G z k) (C z k) (hh z) (S.e z) (S.fill z) k (fix A 0 z)
    (S.pad z) (d z).2.2.1

def flexShare : Programs (fun z ↦ Atomic.Key (P z)) :=
  RandomBits.programs (RandomBits.keySamples S.T (RandomBits.tagged S.T bits m q h)
    R h (fun z ↦ N z+1)) fun z k x ↦
      Meter.DerivedCode.request (location G d z k) (flexDevice G C hh S d T z k)
        x.1 x.2.1 x.2.2

def flexEnc : Programs (fun z ↦ Atomic.Cipher (P z)) :=
  RandomBits.programs (RandomBits.cipherSamples S.T (RandomBits.tagged S.T bits m q h)
    R h N) fun z k x ↦
      Meter.DerivedCode.encrypt (location G d z k) (flexDevice G C hh S d T z k)
        x.1 x.2.1 x.2.2

def rawShare : Programs (fun z ↦ Atomic.Key (P z)) :=
  RandomBits.programs (RandomBits.keySamples S.T (RandomBits.original S.T bits m q h)
    R h N) fun z k x ↦
      Meter.OriginalCode.request (location G d z k) (rawDevice G C hh S d A z k)
        x.1 x.2.1 x.2.2

def rawEnc : Programs (fun z ↦ Atomic.Cipher (P z)) :=
  RandomBits.programs (RandomBits.cipherSamples S.T (RandomBits.original S.T bits m q h)
    R h N) fun z k x ↦
      Meter.OriginalCode.encrypt (location G d z k) (rawDevice G C hh S d A z k)
        x.1 x.2.1 x.2.2

def rawExpose : Programs (fun z ↦ Atomic.Output (P z) (bits z)) :=
  RandomBits.programs (RandomBits.Original.publicSamples S.T bits m q h R)
    fun z k x y b ↦ Meter.OriginalCode.output (location G d z k) (rawDevice G C hh S d A z k)
      (x.2,y,b) x.1

variable {G C S T A}
    (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h) (pl : PolyBound L)
    (ok : S.Fast) (price : Efficient C)

include pm pq ph pl ok price

theorem flex_fast (player : FlexFast T) :
    RandomBits.Fast (fun _ ↦ Atomic.keyCost) (flexShare G C hh S d T) ∧
    RandomBits.Fast (fun z ↦ Atomic.cipherCost (Atomic.length P bits z)) (flexEnc G C hh S d T) := by
  obtain ⟨p,pp,judge⟩ := price
  obtain ⟨u,pu,fee⟩ := player.fixed
  have pn := sizes_poly pm pq ph
  have short := (sites_poly pl pq d).clog_two
  have step := Meter.DerivedCode.poly ph pn (Online.Adaptive.view_poly pm pq ph pp pu)
  have lim := fun z k pos ↦ Online.Adaptive.flex_limited (G z k) (C z k) (hh z) (S.enc z) (S.fill z) k
    (fix T 0 z) (S.pad z) (d z).2.2.1 (judge z k pos) (fee 0 z)
  have prep := RandomBits.tagged_fast (S.fast ok) ok.bits pm pq ph
  constructor
  · have pn' := pn.add (PolyBound.const 1)
    apply RandomBits.fast _ (RandomBits.key_fast (S.fast ok) prep short ph pn')
      (step.add (OneKey.Meter.overhead_poly pn'))
    exact fun z k pos x y ↦ Meter.DerivedCode.request_steps (location G d z k) x.1 x.2.1
      (lim z k pos) x.2.2 y
  · apply RandomBits.fast _ (RandomBits.cipher_fast (S.fast ok) prep short ph pn)
      (step.add (Single.Meter.overhead_poly pn))
    exact fun z k pos x ↦
      ⟨fun send ↦ Meter.DerivedCode.encrypt_steps (location G d z k) x.1 x.2.1
        (lim z k pos) x.2.2 send,
        Meter.DerivedCode.encrypt_legal _ _ _ _ _ _ (fun _ _ ↦ rfl)⟩

theorem raw_fast (player : RawFast q A) :
    RandomBits.Fast (fun _ ↦ Atomic.keyCost) (rawShare G C hh S d A) ∧
    RandomBits.Fast (fun z ↦ Atomic.cipherCost (Atomic.length P bits z)) (rawEnc G C hh S d A) ∧
    RandomBits.Fast (fun _ ↦ Atomic.outputCost) (rawExpose G C hh S d A) := by
  obtain ⟨p,pp,judge⟩ := price
  obtain ⟨u,pu,fee⟩ := player.fixed
  have pn := sizes_poly pm pq ph
  have short := (sites_poly pl pq d).clog_two
  have step := Meter.OriginalCode.poly ph pn (Online.Adaptive.view_poly pm pq ph pp pu)
  have lim := fun z k pos ↦ Online.Adaptive.raw_limited (G z k) (C z k) (hh z) (S.e z) (S.fill z) k
    (fix A 0 z) (S.pad z) (d z).2.2.1 (judge z k pos) (fee 0 z)
  have prep := RandomBits.original_fast (S.fast ok) ok.bits pm pq ph
  refine ⟨?_,?_,?_⟩
  · apply RandomBits.fast _ (RandomBits.key_fast (S.fast ok) prep short ph pn)
      (step.add (OneKey.Meter.overhead_poly pn))
    exact fun z k pos x y ↦ Meter.OriginalCode.request_steps (location G d z k) x.1 x.2.1
      (lim z k pos) x.2.2 y
  · apply RandomBits.fast _ (RandomBits.cipher_fast (S.fast ok) prep short ph pn)
      (step.add (Single.Meter.overhead_poly pn))
    exact fun z k pos x ↦
      ⟨fun send ↦ Meter.OriginalCode.encrypt_steps (location G d z k) x.1 x.2.1
        (lim z k pos) x.2.2 send,
        Meter.OriginalCode.encrypt_legal _ _ _ _ _ _ (fun _ _ ↦ rfl)⟩
  · have gen := (RandomBits.public_fast (S.fast ok) ok.bits pm pq ph short).both
      (S.fast ok).pairs.first
    apply RandomBits.fast _ gen step
    exact fun z k pos x y b ↦ Meter.OriginalCode.output_steps (location G d z k)
      (lim z k pos) (x.2,y,b) x.1

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies
