module

public import Proofs.BeeKEM.Security.SelectLevelsFoldEditAll
public import Proofs.BeeKEM.Security.SelectLevelsHitAll

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

namespace Assignment

open RunBook.Repair (charge units wrong expense fits)
open Online.Adaptive (Policy Reader)

variable {R L k w : Nat} {b : User m} {α : Type}

abbrev Route (m n : Nat) := User m → Fin n

abbrev Pattern (m n R : Nat) := (User m → Finset (Fin n)) × (User m → Fin (R+2))

def trim (R u : Nat) : Fin (R+2) := ⟨min u (R+1),Nat.lt_succ_of_le (min_le_right _ _)⟩

theorem trim_sum (f : User m → Nat) (E : Finset (User m)) (R : Nat) :
    (∑ b ∈ E, (trim R (f b)).val) ≤ R ↔ (∑ b ∈ E, f b) ≤ R := by
  refine ⟨fun low ↦ ?_,fun low ↦ le_trans (sum_le_sum fun _ _ ↦ min_le_left _ _) low⟩
  have eq (b) (mem : b ∈ E) : (trim R (f b)).val = f b := by
    have ht : (trim R (f b)).val ≤ R :=
      le_trans (single_le_sum (f := fun x ↦ (trim R (f x)).val)
        (fun _ _ ↦ Nat.zero_le _) mem) low
    change min (f b) (R+1) ≤ R at ht
    exact min_eq_left (by omega)
  rwa [sum_congr rfl eq] at low

def missed (p : Pattern m n R) (x : Route m n) := univ.filter fun b ↦ x b ∉ p.1 b

theorem missed_iff {p : Pattern m n R} {x : Route m n} :
    b ∈ missed p x ↔ x b ∉ p.1 b := by
  simp only [missed,mem_filter,mem_univ,true_and]

def valid (p : Pattern m n R) (x : Route m n) :=
  (∑ b ∈ missed p x, (p.2 b).val) ≤ R

instance (p : Pattern m n R) (x : Route m n) : Decidable (valid p x) := by
  unfold valid
  infer_instance

def bits (m n R : Nat) := (n+(R+2))*(m+1)+1

theorem few (m n R : Nat) : Fintype.card (Pattern m n R) < 2^bits m n R := by
  simp only [Pattern,User,Fintype.card_prod,Fintype.card_fun,Fintype.card_finset,Fintype.card_fin]
  have le := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := R+2)).le (m+1)
  refine (Nat.mul_le_mul_left _ le).trans_lt ?_
  rw [← mul_pow,← pow_add,← pow_mul,bits]
  exact Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self _)

theorem bits_poly {m n : Nat → Nat} (pm : PolyBound m) (pn : PolyBound n) (R : Nat) :
    PolyBound fun z ↦ bits (m z) (n z) R :=
  ((pn.add (PolyBound.const (R+2))).mul (pm.add (PolyBound.const 1))).add (PolyBound.const 1)

end Assignment

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
