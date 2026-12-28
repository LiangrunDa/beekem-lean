module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPaintOften

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Branching

open Finset

namespace Empirical

variable {X V : Type} {A B : Finset X} {C : V → Finset X} {s d n l : Nat}
    {v w : V} {t : Fin s → X}

variable {J : Type} [Fintype J] {M : V → Finset J}

theorem matrix_ok (pos : 0 < Fintype.card J)
    (low : 16*d*(Fintype.card J - (M v).card) ≤ Fintype.card J)
    (large : 4 ≤ 2^s) : Often (blocks M d) s := by
  apply of_likely _ (v := v) _ large
  · rw [Fintype.card_fun]
    exact pow_pos pos _
  rw [Fintype.card_fun,Fintype.card_fin,block_card]
  have bound := accurate pos (Nat.sub_le _ _) low
  rwa [Nat.sub_sub_self (card_le_univ _)] at bound

theorem Often.extract [Fintype V] (yes : Often (blocks M d) s)
    (large : 2*Fintype.card V ≤ 2^s) :
    ∃ v, d*(Fintype.card J - (M v).card) ≤ 16*Fintype.card J := by
  obtain ⟨v,big⟩ := yes.likely large
  rw [Fintype.card_fun,Fintype.card_fin,block_card] at big
  let n := Fintype.card J
  let r := (M v).card
  have le : r ≤ n := card_le_univ _
  have pos : 0 < r^d := by
    change n^d < 16*r^d at big
    omega
  refine ⟨v,?_⟩
  apply Nat.le_of_mul_le_mul_right _ pos
  have upper := Portions.Training.one_hit n (n-r) d (Nat.sub_le ..)
  rw [Nat.sub_sub_self le] at upper
  calc
    _ ≤ (d+1)*(n-r)*r^d := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ _))
    _ ≤ n^(d+1) := upper
    _ = n^d*n := pow_succ ..
    _ ≤ 16*r^d*n := Nat.mul_le_mul_right _ big.le
    _ = 16*n*r^d := by ac_rfl

theorem count_eq [DecidableEq X] (A : Finset X) (t : Fin s → X) :
    count A t = (univ.filter fun i ↦ t i ∈ A).card := by
  unfold count
  apply congrArg Finset.card
  ext i
  simp

theorem trainable_iff {data : Fin s → Fin d → J} :
    data ∈ trainable (blocks M d) s ↔
      ∃ H : Finset (Fin s), s ≤ 2*H.card ∧ ∃ v, ∀ a ∈ H, ∀ i, data a i ∈ M v := by
  classical
  rw [mem_trainable]
  simp only [mem_wins,count_eq]
  constructor
  · rintro ⟨v,win⟩
    exact ⟨_,win,v,fun _ m ↦ block_mem.mp (mem_filter.mp m).2⟩
  rintro ⟨H,size,v,ok⟩
  refine ⟨v,size.trans (Nat.mul_le_mul_left _ (card_le_card ?_))⟩
  exact fun a m ↦ mem_filter.mpr ⟨mem_univ _,block_mem.mpr (ok a m)⟩

end Empirical

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Branching
