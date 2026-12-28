module

public import Proofs.BeeKEM.Security.SelectLevelsBiasRow

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Biased

open Finset

variable {α : Type} {t r N : Nat}

def width (N t r : Nat) := factor t r * (2*N+1)

theorem width_pos (N t r : Nat) : 0 < width N t r :=
  Nat.mul_pos (factor_pos _ _) (Nat.succ_pos _)

def Covers (t r : Nat) (T : CoveringArray.Table α N) :=
  ∀ s u : Finset α, Disjoint s u → s.card ≤ r → u.card ≤ t*r →
    ∃ j, (∀ a ∈ s, T j a = true) ∧ ∀ a ∈ u, T j a = false

theorem exists_table (α : Type) [Fintype α] [DecidableEq α] (t r : Nat) :
    ∃ T : CoveringArray.Table α (width (Fintype.card α) t r), Covers t r T := by
  let req := fun p : Finset α × Finset α ↦
    Disjoint p.1 p.2 ∧ p.1.card ≤ r ∧ p.2.card ≤ t*r
  let β := {p : Finset α × Finset α // req p}
  let S := fun b : β ↦ good t b.val.1 b.val.2
  have large (b : β) : Fintype.card (Seed α t) ≤ factor t r * (S b).card :=
    good_bound b.property.1 b.property.2.1 b.property.2.2
  have few : Fintype.card β < 2^(2*Fintype.card α+1) := by
    have lo : Fintype.card β ≤ Fintype.card (Finset α × Finset α) :=
      Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    rw [Fintype.card_prod,Fintype.card_finset] at lo
    rw [two_mul,pow_succ,pow_add]
    have : 0 < 2^Fintype.card α * 2^Fintype.card α := by positivity
    omega
  obtain ⟨v,all⟩ := hit_all S large (factor_pos t r) few
  refine ⟨fun j ↦ pattern (v j),fun s u apart small few ↦ ?_⟩
  obtain ⟨j,hj⟩ := all ⟨(s,u),apart,small,few⟩
  have hit : v j ∈ good t s u := hj
  obtain ⟨yes,no⟩ := (mem_filter.mp hit).2
  exact ⟨j,fun a h ↦ decide_eq_true (yes a h),fun a h ↦ decide_eq_false (no a h)⟩

theorem Covers.pattern {T : CoveringArray.Table α N} (cover : Covers t r T) (s : Finset α)
    (v : α → Bool) (rare : (s.filter fun a ↦ v a = true).card ≤ r) (few : s.card ≤ t*r) :
    ∃ j, CoveringArray.Agrees s v (T j) ∧ (s.filter fun a ↦ T j a = true).card ≤ r := by
  let on := s.filter fun a ↦ v a = true
  let off := s.filter fun a ↦ v a = false
  have apart : Disjoint on off := disjoint_left.mpr fun _ a b ↦
    Bool.false_ne_true ((mem_filter.mp b).2.symm.trans (mem_filter.mp a).2)
  obtain ⟨j,yes,no⟩ := cover on off apart rare ((card_le_card (filter_subset _ _)).trans few)
  have eq : CoveringArray.Agrees s v (T j) := by
    intro a ha
    cases hv : v a
    · exact no a (mem_filter.mpr ⟨ha,hv⟩)
    exact yes a (mem_filter.mpr ⟨ha,hv⟩)
  refine ⟨j,eq,?_⟩
  rwa [filter_congr (s := s) (q := fun a ↦ v a = true) (fun a ha ↦ by rw [eq a ha])]

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Biased
