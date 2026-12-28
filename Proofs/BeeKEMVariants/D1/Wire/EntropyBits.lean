module

public import Proofs.BeeKEMVariants.D1.Wire.EntropyReal

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1Wire.Entropy

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Stage Finset
open scoped BigOperators

variable {M n b k : ℕ} {I : Type}

def direction : Option Bool ≃ Fin 3 where
  toFun
    | none => 0
    | some false => 1
    | some true => 2
  invFun i := if i = 0 then none else some (decide (i = 2))
  left_inv := by rintro (_ | _ | _) <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def order (d : Finset ℕ) (live : Bool) :
    SeedIx d live ≃ Fin (3*d.card + 2*live.toNat) :=
  let parents := (Equiv.prodCongr (d.orderIsoOfFin rfl).toEquiv.symm direction).trans
    finProdFinEquiv
  let edge := Equiv.refl (Fin live.toNat)
  let slots := (Equiv.sumCongr edge ((Equiv.sumCongr parents edge).trans finSumFinEquiv)).trans
    finSumFinEquiv
  slots.trans (finCongr (by omega))

def rowBits (e : I ≃ Fin k) (n : ℕ) : (I → Bits n) ≃ Bits (k*n) :=
  (Equiv.curry I (Fin n) Bool).symm.trans
    (Equiv.arrowCongr ((Equiv.prodCongr e (.refl (Fin n))).trans finProdFinEquiv) (.refl Bool))

def appendBits (n b : ℕ) : Bits n × Bits b ≃ Bits (n+b) :=
  (Equiv.sumArrowEquivProdArrow (Fin n) (Fin b) Bool).symm.trans
    (Equiv.arrowCongr finSumFinEquiv (.refl Bool))

def width (d : Finset ℕ) (live : Bool) (n b : ℕ) :=
  (3*d.card + 2*live.toNat)*n + live.toNat*b

def flatten (d : Finset ℕ) (live : Bool) (n b : ℕ) :
    Sparse d live n b ≃ Bits (width d live n b) :=
  (Equiv.prodCongr (rowBits (order d live) n) (rowBits (.refl (Fin live.toNat)) b)).trans
    (appendBits _ _)

theorem bit_mean (d : Finset ℕ) (live : Bool) (f : Sparse d live n b → ℝ) :
    (𝔼 s, f s) = 𝔼 w : Bits (width d live n b), f ((flatten d live n b).symm w) :=
  Fintype.expect_equiv (flatten d live n b) _ _ (fun s ↦ by rw [Equiv.symm_apply_apply])

variable (C : Local) (z : ℕ) (h : Variants.C1.History (Fin M)) (old : ℕ → Patch Word Word)
    (a : Variants.C1.Event (Fin M))

def sample (n b : ℕ) (w : Bits (width (dirty h a) a.row.isSome n b)) : Work (Result b) :=
  sparse C z h old a ((flatten (dirty h a) a.row.isSome n b).symm w)

theorem sample_cost (n b : ℕ) (w : Bits (width (dirty h a) a.row.isSome n b)) :
    (sample C z h old a n b w).cost.randomBits n b = width (dirty h a) a.row.isSome n b := by
  rw [sample,sparse_cost]
  rfl

theorem sample_mean (n : ℕ) (shape : ∀ i ∈ dirty h a, 0 < i ∧ i < M)
    (f : Work (Result b) → ℝ) :
    (𝔼 x : Block M n b, f (full C z h old a x)) =
      𝔼 w : Bits (width (dirty h a) a.row.isSome n b), f (sample C z h old a n b w) :=
  (full_mean C z h old a (n := n) shape f).trans
    (bit_mean _ _ (fun s ↦ f (sparse C z h old a s)))

theorem sample_project (x : Block M n b) :
    sample C z h old a n b
      (flatten (dirty h a) a.row.isSome n b (project (dirty h a) a.row.isSome x)) =
        full C z h old a x := by
  rw [sample,Equiv.symm_apply_apply,sparse_project]

end BeeKEMVariants.Dynamic.D1Wire.Entropy
