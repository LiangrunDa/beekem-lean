module

public import Proofs.BeeKEM.PPT.Frontier.RepeatFinal
public import Proofs.BeeKEM.Security.SelectLevelsFoldPrograms

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select
open Live.Wide.Select.Levels (Groups Trials Profile)
open Live.Wide.Select.Levels.Online
open Live.Wide.Select.Levels.Online.Adaptive (Policy Listing Jobs)
open AllowedTargets (combine)
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Oracle
open Layers (Seat Card card cardEncoding Cell cellEnc address decode decode_value splitRow rows
  rowCount direction width FlexSheet FlexSheets RawSheet RawSheets)
open Select.Meter.Actor (Tagged select)
open Phase.Private (fix)

namespace Moving

open Levels.Meter (Place)

abbrev Plans (m q L r : Nat → Nat) := ∀ z, Nat → Fin (Phase.Private.count r z) →
  Wide.Slot (q z) → Listing (m z) (q z) (L z)

def size (L h : Nat → Nat) (z : Nat) := L z * (h z + 1)

abbrev JobsAt (m q t L : Nat) := Fin t → Wide.Slot q → Jobs m q L

variable {P : Suite} {n m q h t L : Nat} {σ : Type} (G : JobsAt m q t L)
    (hh : 0 < h) (enc : P.DK → Bits n) (e : P.SK ↪ Bits n)
    (fill : P.SK) (k : Nat) (A : Fin t → Tagged P m n q σ)
    (B : Fin t → Select.Meter.Actor.Code P m n σ) (pad : Bits n)

def routine (J : Jobs m q L) (r : Fin L) :
    Adaptive.Routine (J.policy r) (J.test r) :=
  ⟨⟨fun t ↦ ⟨(J.policy r).rows t,1⟩,fun _ ↦ rfl⟩,
   ⟨fun t ↦ ⟨J.test r t,1⟩,fun _ ↦ rfl⟩⟩

def site (x : Fin (rows t q L)) (j : Wide.Slot q) : Place m q :=
  let (a,i,r) := splitRow x
  ((G a i).profile r,j)

def flexCell (x : Fin (rows t q L)) (j : Wide.Slot q) (b : Bool) :=
  let (a,i,r) := splitRow x
  let J := G a i
  Adaptive.flex (J.policy r) (J.depth r) (J.test r) hh fill k pad i j
    (direction i j b) (select (A a)) enc

def rawCell (x : Fin (rows t q L)) (j : Wide.Slot q) (b : Bool) :=
  let (a,i,r) := splitRow x
  let J := G a i
  Adaptive.raw (J.policy r) (J.depth r) (J.test r) hh fill k pad i j
    (direction i j b) e ((B a).player (q+1))

def flexSheet : FlexSheet P n m q h (rows t q L) where
  site := site G
  cell := flexCell G hh enc fill k A pad
  device x b :=
    let v := (finProdFinEquiv.symm x : Fin (rows t q L) × Wide.Slot q)
    let a := (splitRow v.1).1
    let i := (splitRow v.1).2.1
    let r := (splitRow v.1).2.2
    let j := v.2
    let J := G a i
    { run := fun ps w pk vs out ↦
        let cache := Cost.Path.table fun l ↦ (⟨enc (out l),4⟩ : Cost.Tick _)
        let run := Adaptive.Eval.compute (J.depth r) (routine J r)
          hh (derived enc) fill k (A a) pad i j (direction i j b) ps w pk vs cache.value
        ⟨run.value, run.steps + cache.steps + 8⟩
      correct := by
        intro ps w pk vs out
        simp only [Cost.Path.table_value,Adaptive.Eval.compute_value]
        rfl }

def rawSheet : RawSheet P n m q h (rows t q L) where
  site := site G
  cell := rawCell G hh e fill k B pad
  device x b :=
    let v := (finProdFinEquiv.symm x : Fin (rows t q L) × Wide.Slot q)
    let a := (splitRow v.1).1
    let i := (splitRow v.1).2.1
    let r := (splitRow v.1).2.2
    let j := v.2
    let J := G a i
    { run := fun ps w vs out ↦
        Adaptive.Eval.compute (J.depth r) (routine J r)
          hh (plain e) fill k (Select.Meter.Actor.fixed q (B a)) pad i j (direction i j b)
          ps w (Derived.tags w.1.1.1 j) vs out
      correct := by
        intro ps w vs out
        rw [Adaptive.Eval.compute_value]
        rfl }

section Family

variable {P : Nat → Suite} {bits m q h L r : Nat → Nat} {σ : Nat → Type}
    (G : Plans m q L r) (hh : ∀ z, 0 < h z) (S : Setup P bits)

def batch (G : Plans m q L r) (h : Nat → Nat) (z k : Nat) :
    JobsAt (m z) (q z) (Phase.Private.count r z) (size L h z) :=
  fun a i ↦ (G z k a i).expand (h z)

def flexPlan (T : Phase.Private.Tagged P bits m q σ r) :
    FlexSheets P bits m q h (rowCount q (size L h) r) :=
  fun z k ↦ flexSheet (batch G h z k) (hh z) (S.enc z) (S.fill z) k
    (fun a ↦ fix T a.val z) (S.pad z)

def rawPlan (D : Phase.Private.Original P bits m σ r) :
    RawSheets P bits m q h (rowCount q (size L h) r) :=
  fun z k ↦ rawSheet (batch G h z k) (hh z) (S.e z) (S.fill z) k
    (fun a ↦ fix D a.val z) (S.pad z)

end Family

end Moving

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
