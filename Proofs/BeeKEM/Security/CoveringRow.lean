module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace Proofs.BeeKEM.Security.CoveringArray

open Finset

variable {α : Type} [Fintype α] [DecidableEq α] {d l : Nat}

abbrev Row (α : Type) := α → Bool

def Agrees (s : Finset α) (v r : Row α) : Prop := ∀ a ∈ s, r a = v a

instance (s : Finset α) (v r : Row α) : Decidable (Agrees s v r) := by
  unfold Agrees
  infer_instance

def good (s : Finset α) (v : Row α) : Finset (Row α) :=
  univ.filter (Agrees s v)

def bad (s : Finset α) (v : Row α) : Finset (Row α) :=
  univ.filter fun r ↦ ¬ Agrees s v r

theorem counts (s : Finset α) (v : Row α) :
    (bad s v).card + (good s v).card = 2 ^ Fintype.card α := by
  rw [add_comm, bad, good, card_filter_add_card_filter_not, card_univ]
  simp [Row]

theorem good_lower (s : Finset α) (v : Row α) :
    2 ^ (Fintype.card α - s.card) ≤ (good s v).card := by
  let build (r : {a // a ∉ s} → Bool) : Row α := fun a ↦ if h : a ∈ s then v a else r ⟨a,h⟩
  let f : ({a // a ∉ s} → Bool) → (good s v) := fun r ↦
    ⟨build r, mem_filter.mpr ⟨mem_univ _, fun a ha ↦ dite_eq_left ha⟩⟩
  have inj : Function.Injective f := by
    intro r u eq
    funext a
    have z := congrFun (congrArg Subtype.val eq) a.val
    simpa only [f, build, dite_eq_right a.property] using z
  have card : Fintype.card {a // a ∉ s} = Fintype.card α - s.card := by
    rw [Fintype.card_subtype_compl (fun a ↦ a ∈ s)]
    simp
  simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_bool, card] using
    Fintype.card_le_of_injective f inj

theorem lower (s : Finset α) (v : Row α) (small : s.card ≤ d) :
    2 ^ Fintype.card α ≤ 2 ^ d * (good s v).card := by
  have h : Fintype.card α ≤ d + (Fintype.card α - s.card) := by omega
  refine le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) h) ?_
  rw [pow_add]
  exact Nat.mul_le_mul_left _ (good_lower _ _)

theorem power_step (a g n : Nat) :
    a^(n+1) + (n+1) * g * a^n ≤ (a+g)^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ = (a^(n+1) + (n+1)*g*a^n)*a + a^(n+1)*g := by ring
      _ ≤ (a+g)^(n+1)*a + (a+g)^(n+1)*g :=
        Nat.add_le_add (Nat.mul_le_mul_right _ ih)
          (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_add_right _ _) _))
      _ = (a+g)^(n+1+1) := by rw [← mul_add, pow_succ (a+g) (n+1)]

theorem half (s : Finset α) (v : Row α) (small : s.card ≤ d) :
    2 * (bad s v).card ^ (2^d) ≤ (2 ^ Fintype.card α) ^ (2^d) := by
  have pos : 0 < 2^d := by positivity
  have scale := lower s v small
  rw [← counts s v] at scale ⊢
  obtain ⟨n, eq⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  rw [eq] at scale ⊢
  apply le_trans _ (power_step _ _ _)
  rw [two_mul]
  apply Nat.add_le_add_left
  rw [pow_succ, mul_comm]
  exact Nat.mul_le_mul_right _ ((Nat.le_add_right _ _).trans scale)

end Proofs.BeeKEM.Security.CoveringArray
