module

public import Proofs.BeeKEM.PPT.Frontier.Input
public import Proofs.BeeKEM.PPT.Frontier.Engine
import Mathlib.Data.List.GetD

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live.Wide.Select Live.Wide.Select.Common

def readBit (x : Word) (i : Nat) := x.getD i false

theorem readBit_time : ComputableInPolyTime (fun x : Word × Nat ↦ readBit x.1 x.2)
    (encProd encBits encUnary) encBool :=
  listGetDWithInput ((bits_encList_polyTime encBool).1.comp
    (ComputableInPolyTime.fst encBits encUnary)) (ComputableInPolyTime.snd encBits encUnary) false

theorem readBit_ofFn {n : Nat} (v : Fin n → Bool) (i : Fin n) :
    readBit (List.ofFn v) i.val = v i := by
  rw [readBit, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

def bitTab (n : Nat) (f : Nat → Bool) : Word := (List.range n).map f

theorem bitTab_time {A : Type} {enc : A ↪ Word} {n : A → Nat} {f : A → Nat → Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (hf : ComputableInPolyTime (fun z : A × Nat ↦ f z.1 z.2) (encProd enc encUnary) encBool) :
    ComputableInPolyTime (fun a ↦ bitTab (n a) (f a)) enc encBits :=
  (bits_encList_polyTime encBool).2.comp (mapWith hf id' (unary_range' hn))

theorem bitTab_value {n : Nat} {v : Fin n → Bool} {f : Nat → Bool}
    (ok : ∀ i : Fin n, f i.val = v i) : bitTab n f = List.ofFn v := by
  unfold bitTab
  refine List.ext_getElem (by simp) ?_
  intro i _ hi
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
  exact ok ⟨i, by simpa using hi⟩

def maskBits {M Q : Nat} (R : Mask M Q) : Word × Word :=
  (List.ofFn R.initial, List.ofFn R.row)

def cutBits (s : Nat) (x : Word × Word) : Word × Word :=
  (x.1, bitTab x.2.length fun i ↦ if i < s then readBit x.2 i else false)

theorem cutBits_value {M Q : Nat} (s : Live.Wide.Slot Q) (R : Mask M Q) :
    cutBits s.val (maskBits R) = maskBits (Pack.partialMask s R) := by
  simp only [cutBits, maskBits, Pack.partialMask, List.length_ofFn]
  apply congrArg (Prod.mk _)
  apply bitTab_value
  intro i
  rw [readBit_ofFn]
  rfl

theorem cutBits_time : ComputableInPolyTime (fun x : Nat × Word × Word ↦ cutBits x.1 x.2)
    (encProd encUnary (encProd encBits encBits)) (encProd encBits encBits) := by
  let masks := encProd encBits encBits
  let input := encProd encUnary masks
  have s := ComputableInPolyTime.fst encUnary masks
  have x := ComputableInPolyTime.snd encUnary masks
  have rows := x.snd'
  have base := ComputableInPolyTime.fst input encUnary
  have i := ComputableInPolyTime.snd input encUnary
  have old := readBit_time.comp ((rows.comp base).prod i)
  exact x.fst'.prod (bitTab_time (length_bits.comp rows)
    ((unary_lt' i (s.comp base)).ite_decide old (.const false)))

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
