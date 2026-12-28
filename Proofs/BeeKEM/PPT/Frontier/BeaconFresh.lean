module

public import Proofs.BeeKEM.PPT.Frontier.BeaconBase

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Beacon

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide
open Phase.Learning.BatchFit.Prune.Sampling (Setup)

def fresh (names : Word) : Bool :=
  allBelow (len names) fun i ↦ allBelow (len names) fun j ↦
    Inspect.implies (decide (get names i = get names j)) (decide (i = j))

theorem fresh_time : ComputableInPolyTime fresh encBits encBool := by
  have names := id' (encIn := encBits)
  have first := ComputableInPolyTime.fst encBits encUnary
  have outer := ComputableInPolyTime.fst (encProd encBits encUnary) encUnary
  have j := ComputableInPolyTime.snd (encProd encBits encUnary) encUnary
  have table := names.comp outer.fst'
  have x := get_time table outer.snd'
  have y := get_time table j
  exact allBelow_time (len_time names) (allBelow_time (len_time (names.comp first))
    (Inspect.implies_time (x.decide_eq' y) (outer.snd'.decide_eq' j)))

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits} {W : Wire P}

theorem fresh_iff (W : Wire P) (z M : Nat) (pk : User M → (P z).PK) :
    fresh (publicCode W z pk) = true ↔ Function.Injective pk := by
  simp only [fresh,publicCode,len_arr,allBelow_iff,get_arr,
    Inspect.implies_iff,decide_eq_true_eq,(W.pk z).injective.eq_iff,Fin.val_inj]
  rfl

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Beacon
