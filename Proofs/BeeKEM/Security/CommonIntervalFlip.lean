module

public import Proofs.BeeKEM.Security.CommonIntervalBinary

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Binary

open Finset

variable {α : Type} [Fintype α] [DecidableEq α] {F H : Finset (Assignment α)}
    {i j : α} {b c : Bool} {x v : Assignment α}

theorem Implies.double (link : Implies F i b j c) (ne : i ≠ j)
    (closed : ∀ x ∈ Binary.part F i b, Function.update x i (!b) ∈ F) :
    2 * (Binary.part F i b).card ≤ (part F j c).card := by
  let A := Binary.part F i b
  let B := part (part F j c) i (!b)
  have inside : A ⊆ part F j c := by
    intro y hy
    obtain ⟨mem, eq⟩ := mem_part.mp hy
    exact mem_part.mpr ⟨mem, link _ mem eq⟩
  have separate : Disjoint A B := by
    refine disjoint_left.mpr ?_
    intro y hx hy
    exact (Bool.not_eq_self b).mp ((mem_part.mp hy).2.symm.trans (mem_part.mp hx).2)
  have le : A.card ≤ B.card := by
    apply card_le_card_of_injOn (fun y ↦ Function.update y i (!b))
    · intro y hy
      exact mem_part.mpr ⟨mem_part.mpr ⟨closed y hy, (Function.update_of_ne ne.symm _ y).trans
        (mem_part.mp (inside hy)).2⟩, Function.update_self ..⟩
    · intro u hu z hz eq
      funext a
      by_cases same : a = i
      · subst a
        exact (mem_part.mp hu).2.trans (mem_part.mp hz).2.symm
      simpa only [Function.update_of_ne same] using congrFun eq a
  rw [two_mul]
  exact (Nat.add_le_add_left le _).trans ((card_union_of_disjoint separate).symm.le.trans
    (card_le_card (union_subset inside part_sub)))

theorem PairwiseTest.reverse (test : PairwiseTest F) (active : i ∈ changing F)
    (hx : x ∈ Binary.part F i b) (fail : Function.update x i (!b) ∉ F) :
    ∃ j, i ≠ j ∧ j ∈ changing F ∧ ∃ c, Implies F i (!b) j c := by
  have mem := (mem_part.mp hx).1
  have ok := (compatible mem).update active (!b)
  obtain ⟨a, d, ne, ha, hd, link⟩ := test.block ⟨_, mem⟩ ok fail
  by_cases ai : a = i
  · subst a
    exact ⟨d, ne, hd, _, by rw [Function.update_self] at link; exact link⟩
  have yes := link x mem (Function.update_of_ne ai _ x).symm
  have di : d = i := by
    by_contra no
    rw [Function.update_of_ne no] at yes
    exact (Bool.not_eq_self _).mp yes.symm
  subst d
  refine ⟨a, ne.symm, ha, !(x a), fun y hy first ↦ opposite ?_⟩
  intro eq
  have last := link y hy (eq.trans (Function.update_of_ne ai _ x).symm)
  rw [Function.update_self] at last
  exact (Bool.not_eq_self _).mp (last.symm.trans first)

def Improves (F H : Finset (Assignment α)) : Prop :=
  ((changing H).card + 1 ≤ (changing F).card ∧ 2 * F.card ≤ 3 * H.card) ∨
  ((changing H).card + 2 ≤ (changing F).card ∧ 4 * F.card ≤ 9 * H.card)

theorem PairwiseTest.improve (test : PairwiseTest F) (live : F.Nonempty)
    (ok : Compatible F v) (bad : v ∉ F) :
    ∃ i ∈ changing F, ∃ b, Improves F (Binary.part F i b) := by
  by_cases high : ∃ i ∈ changing F, ∃ b, 2 * F.card ≤ 3 * (Binary.part F i b).card
  · obtain ⟨i, hi, b, le⟩ := high
    exact ⟨i, hi, b, .inl ⟨part_drop hi b, le⟩⟩
  push Not at high
  obtain ⟨i, j, ne, hi, hj, link⟩ := test.block live ok bad
  by_cases big : 4 * F.card ≤ 9 * (Binary.part F i (v i)).card
  · exact ⟨i, hi, _, .inr ⟨link.drop hi hj ne, big⟩⟩
  have partition := part_split F i (v i)
  have alt : ∃ x ∈ Binary.part F i (v i), Function.update x i (!v i) ∉ F := by
    by_contra! closed
    have spread := link.double ne closed
    have h₁ := high i hi (!v i)
    have h₂ := high j hj (!v j)
    omega
  obtain ⟨x, hx, fail⟩ := alt
  obtain ⟨d, diff, hd, c, reverse⟩ := test.reverse hi hx fail
  exact ⟨i, hi, _, .inr ⟨reverse.drop hi hd diff, by omega⟩⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Binary
