module

public import Proofs.BeeKEM.PPT.Frontier.Desk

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
open Phase.Private.Window
open Lottery.AddressSampler (rank)
variable {L w : Nat → Nat} {σ : Nat → Type}
    {H : Book m q L w} {p : Inputs S W m q r}
    {B : Nat → Phase.Private.Original P bits m σ r}
    {U : Nat → Phase.Private.Tagged P bits m q σ r} {c : Bool}

open Pack
open Pack.Keyed (Policy)

namespace Desk
section
variable {D : Suite} {n M Q h u : Nat}

def Accepted (c : Bool) (k : Nat) (t : Transcript (User M)) :=
  if c then t.guess = true else Game.Accept k true t

structure Correct (d : Desk) (x : CellInput) (F : Policy.Family D M Q h u)
    (hh : 0 < h) (f : MapKey D n) (fill : D.SK) (k : Nat) (π : Derived.Tagged D n M Q)
    (pad : Bits n) (c : Bool) (j : Wide.Slot Q) (b : Bool) (i : Fin u)
    (v : Pack.Input D n M Q h) : Prop where
  rowId : Fields.rowId x = i.val
  slotId : Fields.slotId x = j.val
  initial : ∀ (R : Mask M Q) (l : Fin u) (a : User M),
    d.start ((x,l.val),a.val) = (F v.tags).first (Keyed.view R j v) l a
  read : ∀ (R : Mask M Q) (l : Fin u) (s : Wide.Slot Q),
    d.decideRow (((x,d.replay (x,maskBits R)),l.val),s.val) =
      (F v.tags).row (Keyed.view R j v) l s (transcript R hh f fill k π pad j b v).log
  fits : ∀ (R L : Mask M Q),
    d.valid ((x,d.replay (x,maskBits R)),maskBits L) = true ↔
      ValidMask (F v.tags).use k (transcript R hh f fill k π pad j b v) L
  passes : ∀ R : Mask M Q,
    d.pass (x,d.replay (x,maskBits R)) = true ↔
      Accepted c k (transcript R hh f fill k π pad j b v)

variable {d : Desk} {x : CellInput} {F : Policy.Family D M Q h u}
    {hh : 0 < h} {f : MapKey D n} {fill : D.SK} {k : Nat} {π : Derived.Tagged D n M Q}
    {pad : Bits n} {j : Wide.Slot Q} {b : Bool} {i : Fin u} {v : Pack.Input D n M Q h}
    (ok : Correct d x F hh f fill k π pad c j b i v)
    (hm : m x.1.1.1.1 = M) (hq : q x.1.1.1.1 = Q)

theorem mask_eq_iff {R L : Mask M Q} : maskBits R = maskBits L ↔ R = L := by
  refine ⟨fun eq ↦ ?_, congrArg maskBits⟩
  have h₁ : R.initial = L.initial := by
    funext a
    exact (readBit_ofFn _ a).symm.trans
      ((congrArg (fun z ↦ readBit z.1 a.val) eq).trans (readBit_ofFn _ a))
  have h₂ : R.row = L.row := by
    funext a
    exact (readBit_ofFn _ a).symm.trans
      ((congrArg (fun z ↦ readBit z.2 a.val) eq).trans (readBit_ofFn _ a))
  cases R
  cases L
  congr

include ok hm hq

theorem Correct.selected (R : Mask M Q) (l : Fin u) :
    d.select m q x (d.replay (x,maskBits R)) l.val =
      maskBits (((F v.tags).plan (Keyed.view R j v)).selected l
        (transcript R hh f fill k π pad j b v)) := by
  simp only [select,hm,hq]
  exact Prod.ext (bitTab_value (ok.initial R l)) (bitTab_value (ok.read R l))

theorem Correct.prior (R : Mask M Q) :
    d.prior m q x (d.replay (x,maskBits R)) = true ↔
      let t := transcript R hh f fill k π pad j b v
      ∀ l < i, ¬ ValidMask (F v.tags).use k t
        (((F v.tags).plan (Keyed.view R j v)).selected l t) := by
  rw [Desk.prior, ok.rowId, allBelow_iff]
  constructor
  · intro pass t l lt
    have one := pass ⟨l.val,lt⟩
    simp only [Bool.not_eq_true', ← Bool.not_eq_true, ok.selected hm hq R l, ok.fits] at one
    exact one
  · intro h a
    let l : Fin u := ⟨a.val,a.isLt.trans i.isLt⟩
    have e := ok.selected hm hq R l
    change d.select m q x _ a.val = _ at e
    rw [e, Bool.not_eq_true', ← Bool.not_eq_true, ok.fits]
    exact h l a.isLt

theorem Correct.checks : (d.checks m q).Correct x F hh f fill k π pad c j b i v := by
  constructor
  · intro R a
    simpa only [Desk.checks, ok.rowId] using (ok.initial R i a)
  · intro R s
    simpa only [Desk.checks, ok.rowId] using (ok.read R i s)
  · intro R
    rw [Bool.eq_iff_iff, finishMask_iff]
    have bit : readBit (maskBits R).2 j.val = R.row j := readBit_ofFn R.row j
    simp only [Desk.checks, done, ok.rowId, ok.slotId, bit, ok.selected hm hq, Bool.and_eq_true,
      decide_eq_true_eq, mask_eq_iff, ok.fits, ok.passes, ok.prior hm hq, Accepted]

end
end Desk

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
