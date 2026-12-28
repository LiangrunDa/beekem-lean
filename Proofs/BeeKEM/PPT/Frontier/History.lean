module

public import Proofs.BeeKEM.PPT.Frontier.Packet
import Mathlib.Data.List.GetD

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits} {W : Wire P}
    {M Q : Nat} {z : Nat} {A : Type} {enc : A ↪ Word}

def addMsg (x : Nat) (pk : Word) : Word := pair (encUnary 0) (pair (encUnary x) pk)

def removeMsg (x : Nat) (old : Word) : Word := pair (encUnary 1) (pair (encUnary x) old)

def updateMsg (x : Nat) (patch old : Word) : Word :=
  pair (encUnary 2) (pair (encUnary x) (pair patch old))

def msgCode (W : Wire P) (z : Nat) : Message (User M) (P z) → Word
  | .add x pk => addMsg x.val (W.pk z pk)
  | .remove x ks => removeMsg x.val (encList encBits (ks.map (W.pk z)))
  | .update x path ks =>
    updateMsg x.val (patchCode W z path) (encList encBits (ks.map (W.pk z)))

def msgArray (W : Wire P) (z Q : Nat) (N : Network (User M) (P z)) : Word :=
  tab (Q+2) (fun i ↦ msgCode W z (N.msg i))

theorem list_tab (n : Nat) (f : Nat → Word) :
    list (tab n f) = (List.range n).map f :=
  (Decoder.list Decoder.bits).decode_enc _

theorem get_tab {n i : Nat} (h : i < n) (f : Nat → Word) : get (tab n f) i = f i := by
  rw [get, list_tab, List.getD_eq_getElem _ _ (by simpa using h),
    List.getElem_map, List.getElem_range]

theorem get_msgArray (W : Wire P) (z Q : Nat) (N : Network (User M) (P z))
    {i : Nat} (hi : i < Q+2) : get (msgArray W z Q N) i = msgCode W z (N.msg i) :=
  get_tab hi _

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
