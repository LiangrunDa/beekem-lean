module

public import Proofs.BeeKEM.PPT.Frontier.Search
public import Proofs.BeeKEM.PPT.Frontier.Agreement
public import Proofs.BeeKEM.PPT.Frontier.Locate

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
open IdealSecret (Bits)

namespace Checks

def execute (g : Checks) (m q : Nat → Nat) (x : CellInput) : Bool :=
  agreesCode x.2 && g.accept (x,g.guess m q x)

theorem Time.execute {g : Checks} (ok : g.Time) (s : Sizes S m q r) :
    ComputableInPolyTime (g.execute m q) cellEncoding encBool := by
  let par := encProd (encProd (encProd encUnary encUnary) encBits)
    (encProd (encProd encUnary encUnary) encBool)
  have a := agreesCode_time.comp (ComputableInPolyTime.snd par encBits)
  exact bool_and' a (ok.accept.comp (id'.prod (ok.guess s)))

section
variable {D : Suite} {n M Q h u : Nat}

structure Correct (g : Checks) (x : CellInput) (F : Policy.Family D M Q h u)
    (hh : 0 < h) (f : MapKey D n) (fill : D.SK) (k : Nat) (A : Derived.Tagged D n M Q)
    (pad : Bits n) (c : Bool) (j : Wide.Slot Q) (b : Bool) (i : Fin u)
    (v : Pack.Input D n M Q h) : Prop where
  initial : ∀ (R : Mask M Q) (a : User M),
    g.first (x,a.val) = (F v.tags).first (Keyed.view R j v) i a
  row : ∀ (R : Mask M Q) (s : Wide.Slot Q),
    g.row ((x,s.val),maskBits R) = (F v.tags).row (Keyed.view R j v) i s
      (transcript R hh f fill k A pad j b v).log
  accept : ∀ R : Mask M Q, g.accept (x,maskBits R) =
    finishMask F hh f fill k A pad c j b i v R

variable {g : Checks} {x : CellInput} {F : Policy.Family D M Q h u}
    {hh : 0 < h} {f : MapKey D n} {fill : D.SK} {k : Nat} {π : Derived.Tagged D n M Q}
    {pad : Bits n} {j : Wide.Slot Q} {b : Bool} {i : Fin u} {v : Pack.Input D n M Q h}
    (ok : Correct g x F hh f fill k π pad c j b i v)
    (hm : m x.1.1.1.1 = M) (hq : q x.1.1.1.1 = Q)
include ok hm hq

theorem Correct.walk (d : Nat) :
    g.walk m q x d = maskBits (Keyed.unpack
      ((Policy.search F hh f fill k π pad).guess j b i v d)) := by
  induction d with
  | zero =>
    simp only [Checks.walk, Function.iterate_zero_apply, blanks, hm, hq]
    exact Prod.ext (bitTab_value (fun _ ↦ rfl)) (bitTab_value (fun _ ↦ rfl))
  | succ d ih =>
    have step : g.walk m q x (d+1) = g.update m q x (g.walk m q x d) :=
      Function.iterate_succ_apply' _ _ _
    rw [step, ih]
    simp only [update, hm, hq, maskBits]
    let R := Keyed.unpack ((Policy.search F hh f fill k π pad).guess j b i v d)
    apply Prod.ext
    · exact bitTab_value (fun a ↦ ok.initial R a)
    · refine bitTab_value fun s ↦ ?_
      change g.row ((x,s.val),cutBits s.val (maskBits R)) = _
      rw [cutBits_value s R]
      exact ok.row (partialMask s R) s

theorem Correct.execute (e : D.SK ↪ Bits n)
    (agree : agreesCode x.2 = Pack.agrees e v.side.1.1.1) :
    g.execute m q x = observeMask F hh f fill k π pad e c j b i v := by
  simp only [Checks.execute, agree, guess, hm, hq, ok.walk hm hq, ok.accept]
  rfl

end
end Checks

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
