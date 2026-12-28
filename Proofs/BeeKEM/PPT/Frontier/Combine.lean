module

public import Proofs.BeeKEM.PPT.Frontier.Codec

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Source

open Cslib Turing.MultiTapeTM
open ComputableInPolyTime
open Live.Phase.Learning.Meter (Generator)

variable {X Y I : Nat → Type} {G : ∀ z, Generator (X z)} {H : ∀ z, Generator (Y z)}
    {n : Nat → Nat}

private theorem encoded {A : Type} (enc : A ↪ Word) :
    ComputableInPolyTime (fun v ↦ enc v) enc encBits :=
  of_eq fun _ ↦ rfl

def both (g : Source G) (h : Source H) : Source (fun z ↦ (G z).both (H z)) where
  code z v := frame (g.code z v.1, h.code z v.2)
  size := binary_mul' g.size h.size
  read a := frame (g.read (a.1, a.2 / (H a.1).width), h.read (a.1, a.2 % (H a.1).width))
  time := by
    have param := ComputableInPolyTime.fst encUnary encNat
    have index := ComputableInPolyTime.snd encUnary encNat
    have base := h.size.comp param
    have left := g.time.comp (param.prod (binary_div' index base))
    have right := h.time.comp (param.prod (binary_mod' index base))
    exact (encoded (encProd encBits encBits)).comp (left.prod right)
  value z i := congrArg₂ (fun x y ↦ frame (x, y))
    (g.value z i.divNat) (h.value z i.modNat)

private theorem unpack_index {J : Type} {w t : Nat}
    (e : J ≃ Fin t) (s : Fin (w ^ t)) (j : Fin t) :
    (Generator.unpack w e s (e.symm j)).val = s.val / w ^ j.val % w := by
  change (finFunctionFinEquiv.symm s (e (e.symm j))).val = _
  rw [e.apply_symm_apply]
  rfl

def array (g : Source G) (e : ∀ z, I z ≃ Fin (n z))
    (hn : ComputableInPolyTime n encUnary encUnary) :
    Source (fun z ↦ (G z).array (e z)) where
  code z v := encList encBits (List.ofFn (fun i : Fin (n z) ↦ g.code z (v ((e z).symm i))))
  size := binary_pow' g.size hn
  read a := encList encBits ((List.range (n a.1)).map fun j ↦
    g.read (a.1, a.2 / (G a.1).width ^ j % (G a.1).width))
  time := by
    have input := ComputableInPolyTime.fst (encProd encUnary encNat) encUnary
    have digit := ComputableInPolyTime.snd (encProd encUnary encNat) encUnary
    have param := (ComputableInPolyTime.fst encUnary encNat).comp input
    have index := (ComputableInPolyTime.snd encUnary encNat).comp input
    have base := g.size.comp param
    have extract := binary_mod' (binary_div' index (binary_pow' base digit)) base
    have get := g.time.comp (param.prod extract)
    have positions := unary_range' (hn.comp (ComputableInPolyTime.fst encUnary encNat))
    exact (encoded (encList encBits)).comp (mapWith get id' positions)
  value z i := by
    change Fin ((G z).width ^ n z) at i
    rw [(G z).array_value (e z) i]
    apply congrArg (encList encBits)
    refine List.ext_getElem (by simp) ?_
    intro j h₁ h₂
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, ← g.value, unpack_index]

def vector (g : Source G) (hn : ComputableInPolyTime n encUnary encUnary) :
    Source (fun z ↦ (G z).vector (n z)) :=
  g.array (fun z ↦ Equiv.refl (Fin (n z))) hn

end Proofs.BeeKEM.Security.PPT.Frontier.Source
