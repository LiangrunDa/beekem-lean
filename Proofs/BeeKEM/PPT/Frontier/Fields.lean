module

public import Proofs.BeeKEM.PPT.Frontier.Deterministic
import Mathlib.Data.List.GetD

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM
open ComputableInPolyTime
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open _root_.Proofs.BeeKEM.Security.Batch (Public Pair)
open IdealSecret (Bits)
variable {A : Type} {enc : A ↪ Word}
variable {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits} {W : Wire P}

def pair (x y : Word) := frame (x,y)
def left (w : Word) := (unpair w).1
def right (w : Word) := (unpair w).2
def arr {n : Nat} (v : Fin n → Word) : Word := encList encBits (List.ofFn v)
def list (w : Word) : List Word := (Decoder.list Decoder.bits).decode w
def len (w : Word) := (list w).length
def get (w : Word) (i : Nat) := (list w).getD i []
def tab (n : Nat) (f : Nat → Word) := encList encBits ((List.range n).map f)

theorem left_pair (x y : Word) : left (pair x y) = x := by rw [left,pair,unpair_frame]
theorem right_pair (x y : Word) : right (pair x y) = y := by rw [right,pair,unpair_frame]

variable {n : Nat}
theorem list_arr (v : Fin n → Word) : list (arr v) = List.ofFn v :=
  (Decoder.list Decoder.bits).decode_enc _

theorem len_arr (v : Fin n → Word) : len (arr v) = n := by rw [len,list_arr,List.length_ofFn]

theorem get_arr (v : Fin n → Word) (i : Fin n) : get (arr v) i.val = v i := by
  rw [get,list_arr,List.getD_eq_getElem _ _ (by simp),List.getElem_ofFn]

theorem get_arr_of_lt (v : Fin n → Word) {i : Nat} (h : i < n) :
    get (arr v) i = v ⟨i,h⟩ := get_arr v ⟨i,h⟩

theorem tab_eq {f : Nat → Word} {v : Fin n → Word} (ok : ∀ i, f i.val = v i) :
    tab n f = arr v := by
  apply congrArg (encList encBits)
  refine List.ext_getElem (by simp) ?_
  intro j h₁ h₂
  simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn]
  exact ok ⟨j,by simpa using h₂⟩

variable {x y : A → Word} {i : A → Nat}

@[fun_prop] theorem left_time (hx : ComputableInPolyTime x enc encBits) :
    ComputableInPolyTime (fun a ↦ left (x a)) enc encBits := (unpair_time.comp hx).fst'

@[fun_prop] theorem right_time (hx : ComputableInPolyTime x enc encBits) :
    ComputableInPolyTime (fun a ↦ right (x a)) enc encBits := (unpair_time.comp hx).snd'

@[fun_prop] theorem pair_time (hx : ComputableInPolyTime x enc encBits)
    (hy : ComputableInPolyTime y enc encBits) :
    ComputableInPolyTime (fun a ↦ pair (x a) (y a)) enc encBits :=
  frame_time.comp (hx.prod hy)

@[fun_prop] theorem len_time (hx : ComputableInPolyTime x enc encBits) :
    ComputableInPolyTime (fun a ↦ len (x a)) enc encUnary :=
  length_list' ((Decoder.list Decoder.bits).computableInPolyTime.comp hx)

@[fun_prop] theorem get_time (hx : ComputableInPolyTime x enc encBits)
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun a ↦ get (x a) (i a)) enc encBits :=
  listGetDWithInput ((Decoder.list Decoder.bits).computableInPolyTime.comp hx) hi []

@[fun_prop] theorem tab_time {f : A → Nat → Word}
    (hi : ComputableInPolyTime i enc encUnary)
    (hf : ComputableInPolyTime (fun a : A × Nat ↦ f a.1 a.2) (encProd enc encUnary) encBits) :
    ComputableInPolyTime (fun a ↦ tab (i a) (f a)) enc encBits :=
  (mapWith hf id' (unary_range' hi)).of_enc_eq fun _ ↦ rfl

variable {z : Nat} {N H : Nat}

def pairCode (S : Setup P bits) (W : Wire P) (z : Nat) (x : Pair (P z)) : Word :=
  pair (W.pk z x.1) (message S z x.2)

def extraCode (p : Inputs S W m q r) (z : Nat) (u : Batch.Pool.Extra (P z) N) : Word :=
  pair (arr fun j ↦ List.ofFn (S.enc z (u.1 j))) (arr fun j ↦ p.coin.code z (u.2 j))

def rowCode (p : Inputs S W m q r) (z : Nat) (u : Batch.Pool.Local (P z) N) : Word :=
  pair (pairCode S W z u.1) (extraCode p z u.2)

def publicCode (W : Wire P) (z : Nat) (ps : Fin N → (P z).PK) : Word :=
  arr (fun j ↦ W.pk z (ps j))

def cipherCode (W : Wire P) (z : Nat) (cs : Fin N → (P z).CT) : Word :=
  arr (fun j ↦ W.ct z (cs j))

def versionCode (W : Wire P) (z : Nat) (v : Version (P z)) : Word :=
  pair (W.pk z v.pk) (pair (W.pk z v.focus)
    (encList encBits (v.boxes.map fun b ↦ pair (W.pk z b.1) (W.ct z b.2))))

def layersCode (p : Inputs S W m q r) (z : Nat) (u : Fin H → Batch.Pool.Local (P z) N) : Word :=
  arr fun j ↦ rowCode p z (u j)

def pathCode (W : Wire P) (z : Nat) (v : Fin H → Version (P z)) : Word :=
  arr fun j ↦ versionCode W z (v j)

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
