module

public import Proofs.BeeKEM.Security.CoveringRow
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

namespace Proofs.BeeKEM.Security.CoveringArray

open Finset

variable {α : Type} [Fintype α] [DecidableEq α] {d l : Nat}

abbrev Table (α : Type) (l : Nat) := Fin l → Row α

def Covers (d : Nat) (T : Table α l) : Prop :=
  ∀ s : Finset α, s.card ≤ d → ∀ v, ∃ i, Agrees s v (T i)

def failures (d l : Nat) (s : Finset α) (v : Row α) : Finset (Table α l) :=
  univ.filter fun T ↦ s.card ≤ d ∧ ∀ i, ¬ Agrees s v (T i)

def uncovered (α : Type) [Fintype α] [DecidableEq α] (d l : Nat) : Finset (Table α l) :=
  (univ : Finset (Finset α × Row α)).biUnion (fun p ↦ failures d l p.1 p.2)

theorem missed (s : Finset α) (v : Row α) :
    (failures d l s v).card ≤ (bad s v).card ^ l := by
  let f : (failures d l s v) → (Fin l → (bad s v)) :=
    fun t i ↦ ⟨t.val i, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp t.property).2.2 i⟩⟩
  have inj : Function.Injective f := by
    intro t u eq
    exact Subtype.ext (funext fun i ↦ congrArg Subtype.val (congrFun eq i))
  simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] using
    Fintype.card_le_of_injective f inj

theorem single_bound (s : Finset α) (v : Row α) (d r : Nat) :
    2^r * (failures d (2^d*r) s v).card ≤ (2 ^ Fintype.card α) ^ (2^d*r) := by
  by_cases le : s.card ≤ d
  · have estimate := Nat.pow_le_pow_left (half s v le) r
    rw [mul_pow, ← pow_mul, ← pow_mul] at estimate
    exact (Nat.mul_le_mul_left _ (missed s v)).trans estimate
  · simp [failures, le]

theorem count (α : Type) [Fintype α] [DecidableEq α] (d r : Nat) :
    2^r * (uncovered α d (2^d*r)).card ≤
    2^(2*Fintype.card α) * Fintype.card (Table α (2^d*r)) := by
  unfold uncovered
  refine (Nat.mul_le_mul_left _ card_biUnion_le).trans ?_
  rw [mul_sum]
  refine (sum_le_sum (fun p _ ↦ single_bound p.1 p.2 d r)).trans ?_
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id, card_univ, Fintype.card_prod,
    Fintype.card_finset, Table, Row, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, two_mul, pow_add, le_refl]

theorem uncovered_iff (T : Table α l) : T ∈ uncovered α d l ↔ ¬ Covers d T := by
  simp only [uncovered, mem_biUnion, mem_univ, true_and, failures, mem_filter,
    Prod.exists, Covers]
  push Not
  exact ⟨fun ⟨s,v,h,absent⟩ ↦ ⟨s,h,v,absent⟩, fun ⟨s,h,v,absent⟩ ↦ ⟨s,v,h,absent⟩⟩

def width (N d : Nat) := 2^d*(2*N+1)

theorem exists_table (α : Type) [Fintype α] [DecidableEq α] (d : Nat) :
    ∃ T : Table α (width (Fintype.card α) d), Covers d T := by
  let N := Fintype.card α
  have bound := count α d (2*N+1)
  by_contra none
  have all : uncovered α d (width N d) = univ := by
    apply eq_univ_of_forall
    intro T
    exact (uncovered_iff T).mpr fun ok ↦ none ⟨T,ok⟩
  change 2^(2*N+1) * (uncovered α d (width N d)).card ≤
      2^(2*N) * Fintype.card (Table α (width N d)) at bound
  rw [all, card_univ, pow_succ] at bound
  have pos : 0 < Fintype.card (Table α (width N d)) :=
    Fintype.card_pos_iff.mpr ⟨fun _ _ ↦ true⟩
  have gt : 2^(2*N) < 2^(2*N)*2 := by
    have : 0 < 2^(2*N) := by positivity
    omega
  exact (Nat.mul_lt_mul_of_pos_right gt pos).not_ge bound

end Proofs.BeeKEM.Security.CoveringArray
