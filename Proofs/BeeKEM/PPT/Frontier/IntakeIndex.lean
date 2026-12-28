module

public import Proofs.BeeKEM.PPT.Frontier.IntakeShuffle

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Intake

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select
open Phase.Private.Window
open Layers (rowCount splitRow)

def liftIndex (q L r s : Nat → Nat) (z : Nat) (d : Fin (2 ^ s z))
    (x : Fin (Layers.width (rowCount q L r) q z)) :
    Fin (Layers.width (rowCount q L (Extra.width r s)) q z) :=
  let v := (finProdFinEquiv.symm x : Fin (rowCount q L r z) × Wide.Slot (q z))
  let y := (splitRow v.1 : Fin (Phase.Private.count r z) × Wide.Slot (q z) × Fin (L z))
  finProdFinEquiv (splitRow.symm (Extra.join r s z (y.1,d),y.2),v.2)

def shiftIndex (q L s : Nat → Nat) (u : (Nat × Nat) × Word) : Nat :=
  let z := u.1.1
  let n := q z + 1
  let block := n * L z
  let row := u.1.2 / n
  let tag := ofBits u.2 + 2 ^ s z * (row / block)
  u.1.2 % n + n * (row % block + block * tag)

theorem shift_value (q L r s : Nat → Nat) (z : Nat) (d : Fin (2 ^ s z))
    (x : Fin (Layers.width (rowCount q L r) q z)) :
    shiftIndex q L s ((z,x.val),toss (r := s) (z := z) d) = (liftIndex q L r s z d x).val := by
  let n := q z + 1
  let block := n * L z
  let row := x.val / n
  let sub := row % block
  simp only [shiftIndex, toss, rank_word, Equiv.apply_symm_apply]
  change _ = x.val % n + n * ((sub % L z + L z * (sub / L z)) +
    block * (d.val + 2 ^ s z * (row / block)))
  rw [Nat.mod_add_div]

theorem shift_time {q L s : Nat → Nat} (pq : ComputableInPolyTime q encUnary encUnary)
    (pl : ComputableInPolyTime L encUnary encUnary) (ps : ComputableInPolyTime s encUnary encUnary) :
    ComputableInPolyTime (shiftIndex q L s) (encProd (encProd encUnary encNat) encBits) encNat := by
  have params := ComputableInPolyTime.fst (encProd encUnary encNat) encBits
  have z := params.fst'
  have x := params.snd'
  have d := bitsToNat.comp (ComputableInPolyTime.snd (encProd encUnary encNat) encBits)
  have n := unary_to_binary.comp (unary_add' (pq.comp z) (.const 1))
  have block := binary_mul' n (unary_to_binary.comp (pl.comp z))
  have row := binary_div' x n
  have tag := binary_add' d (binary_mul' (binary_two_pow.comp (ps.comp z)) (binary_div' row block))
  exact binary_add' (binary_mod' x n) (binary_mul' n
    (binary_add' (binary_mod' row block) (binary_mul' block tag)))

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Intake
