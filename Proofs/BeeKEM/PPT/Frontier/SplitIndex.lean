module

public import Proofs.BeeKEM.PPT.Frontier.Fields
public import Proofs.BeeKEM.PPT.Frontier.Books

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live
open Phase.Learning.BatchFit.Prune.Sampling (Setup)

def splitIndex (bits q L : Nat → Nat) (x : Nat × Nat) : (Nat × Nat) × (Nat × Nat) :=
  let n := q x.1 + 1
  let outer := Phase.width bits q (fun _ ↦ 1) L x.1 * n
  let inner := L x.1 * n
  let rest := x.2 % outer
  let cell := rest % inner
  ((x.2 / outer, rest / inner), min (L x.1) (cell / n), min n (cell % n))

variable {P : Nat → Suite} {bits m q L r : Nat → Nat} {S : Setup P bits}

theorem splitIndex_value {z : Nat}
    (j : Fin (Phase.Private.slots r (Phase.width bits q (fun _ ↦ 1) L) q z)) :
    ∃ (a : Fin (Phase.Private.count r z)) (d : Phase.Seed (bits z) 1 (q z + 1))
        (i : Fin (L z)) (s : Fin (q z + 1)),
      splitIndex bits q L (z, j.val) = ((a.val, d.val), i.val, s.val) ∧
      ∀ {α : Type} (D : Fin (Phase.Private.count r z) → Phase.Seed (bits z) 1 (q z + 1) →
          Fin (L z * (q z + 1)) → α),
        Phase.collect (fun a ↦ Phase.collect (D a)) j = D a d (finProdFinEquiv (i, s)) := by
  let n := q z + 1
  let seeds := 1 * 2 ^ (bits z * n)
  let outer := j.cast (Nat.mul_assoc (Phase.Private.count r z) (seeds * L z) n)
  let inner := outer.modNat.cast (Nat.mul_assoc seeds (L z) n)
  let cell := inner.modNat
  refine ⟨outer.divNat, inner.divNat, cell.divNat, cell.modNat, ?_, ?_⟩
  · change ((outer.divNat.val, inner.divNat.val), min (L z) cell.divNat.val,
      min n cell.modNat.val) = _
    rw [min_eq_right cell.divNat.isLt.le, min_eq_right cell.modNat.isLt.le]
  · intro α D
    exact congrArg (D outer.divNat inner.divNat) (finProdFinEquiv.apply_symm_apply cell).symm

theorem splitIndex_time (p : Sizes S m q r) (rows : ComputableInPolyTime L encUnary encUnary) :
    ComputableInPolyTime (splitIndex bits q L) (encProd encUnary encNat)
      (encProd (encProd encNat encNat) (encProd encUnary encUnary)) := by
  have z := ComputableInPolyTime.fst encUnary encNat
  have j := ComputableInPolyTime.snd encUnary encNat
  have n := (unary_add' p.queries (.const 1)).comp z
  have l := rows.comp z
  have seeds := binary_mul' (.const 1) (binary_two_pow.comp (unary_mul' (p.secret.comp z) n))
  have outer := binary_mul' (binary_mul' seeds (unary_to_binary.comp l)) (unary_to_binary.comp n)
  have inner := binary_mul' (unary_to_binary.comp l) (unary_to_binary.comp n)
  have rest := binary_mod' j outer
  have cell := binary_mod' rest inner
  have row := binary_min_unary' l (binary_div' cell (unary_to_binary.comp n))
  have slot := binary_min_unary' n (binary_mod' cell (unary_to_binary.comp n))
  exact ((binary_div' j outer).prod (binary_div' rest inner)).prod (row.prod slot)

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
