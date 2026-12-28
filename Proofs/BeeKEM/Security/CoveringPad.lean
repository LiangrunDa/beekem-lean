module

public import Proofs.BeeKEM.Security.CoveringArray
public import Mathlib.Data.Fintype.Sum

@[expose] public section

namespace Proofs.BeeKEM.Security.CoveringArray

open Finset

variable {α : Type} [Fintype α] [DecidableEq α] {d l : Nat}

theorem good_exact (s : Finset α) (v : Row α) :
    (good s v).card = 2 ^ (Fintype.card α - s.card) := by
  apply le_antisymm _ (good_lower s v)
  let f : (good s v) → ({a // a ∉ s} → Bool) := fun r a ↦ r.val a.val
  have inj : Function.Injective f := by
    intro r u eq
    apply Subtype.ext
    funext a
    by_cases ha : a ∈ s
    · exact ((mem_filter.mp r.property).2 a ha).trans ((mem_filter.mp u.property).2 a ha).symm
    · exact congrFun eq ⟨a, ha⟩
  have card : Fintype.card {a // a ∉ s} = Fintype.card α - s.card := by
    rw [Fintype.card_subtype_compl (fun a ↦ a ∈ s)]
    simp
  simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_bool, card] using
    Fintype.card_le_of_injective f inj

abbrev Seed (α : Type) (d : Nat) := Row (α ⊕ Fin d)

def padded (d : Nat) (s : Finset α) : Finset (α ⊕ Fin d) :=
  s.image Sum.inl ∪ (univ : Finset (Fin (d - s.card))).image
    (fun j ↦ Sum.inr (Fin.castLE (Nat.sub_le _ _) j))

omit [Fintype α] in
theorem card_padded (s : Finset α) (small : s.card ≤ d) : (padded d s).card = d := by
  unfold padded
  rw [card_union_of_disjoint, card_image_of_injective _ Sum.inl_injective,
    card_image_of_injective, card_univ, Fintype.card_fin]
  · omega
  · intro i j eq
    exact Fin.ext (congrArg (@Fin.val d) (Sum.inr.inj eq))
  · rw [disjoint_left]
    simp

def pattern (v : Row α) : Seed α d := Sum.elim v (fun _ ↦ false)

def hit (s : Finset α) (v : Row α) (seed : Seed α d) : Bool :=
  decide (Agrees (padded d s) (pattern v) seed)

theorem agrees_of_hit {s : Finset α} {v : Row α} {seed : Seed α d}
    (yes : hit s v seed) : Agrees s v (fun a ↦ seed (.inl a)) := by
  intro a ha
  exact of_decide_eq_true yes (Sum.inl a) (mem_union_left _ (mem_image_of_mem _ ha))

theorem hit_count (s : Finset α) (v : Row α) (small : s.card ≤ d) :
    (univ.filter fun seed : Seed α d ↦ hit s v seed).card = 2 ^ Fintype.card α := by
  simp only [hit, decide_eq_true_eq]
  rw [← good, good_exact, card_padded s small, Fintype.card_sum, Fintype.card_fin,
    Nat.add_sub_cancel]

theorem seed_count (α : Type) [Fintype α] [DecidableEq α] (d : Nat) :
    Fintype.card (Seed α d) = 2 ^ d * 2 ^ Fintype.card α := by
  simp only [Seed, Row, Fintype.card_fun, Fintype.card_sum, Fintype.card_fin, Fintype.card_bool,
    pow_add, mul_comm]

end Proofs.BeeKEM.Security.CoveringArray
