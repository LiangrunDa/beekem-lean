module

public import Proofs.BeeKEM.PPT.Frontier.RankBase

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Ranking

open Live Live.Wide Live.Wide.Select
open Finset

variable {M n : Nat}

private theorem count_loss (n k : Nat) :
    n^k * n ≤ n.descFactorial k * n + k*k*n^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have bad : k * n.descFactorial k * n ≤ k * n^(k+1) := by
      rw [pow_succ,← mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (n.descFactorial_le_pow k))
    calc
      n^(k+1) * n = n^k * n * n := by rw [pow_succ]
      _ ≤ (n.descFactorial k * n + k*k*n^k) * n := Nat.mul_le_mul_right _ ih
      _ = n.descFactorial (k+1) * n + k * n.descFactorial k * n + k*k*n^(k+1) := by
        rw [Nat.descFactorial_mul_self]
        ring
      _ ≤ n.descFactorial (k+1) * n + k * n^(k+1) + k*k*n^(k+1) :=
        Nat.add_le_add_right (Nat.add_le_add_left bad _) _
      _ ≤ n.descFactorial (k+1) * n + (k+1)*(k+1)*n^(k+1) := by
        rw [add_assoc,← add_mul]
        exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by nlinarith)) _

private theorem half (big : 2*((M+1)*(M+1)) ≤ n) :
    n^(M+1) ≤ 2 * n.descFactorial (M+1) := by
  have pos : 0 < n := lt_of_lt_of_le (by positivity) big
  apply Nat.le_of_mul_le_mul_right _ pos
  nlinarith only [count_loss n (M+1),Nat.mul_le_mul_right (n^(M+1)) big]

private theorem ranked_prefix (u : User M ↪o Fin n) (p : Levels.Separator.Order M) (k : Fin (M+2)) :
    ∃ a, part (u ∘ p) a = Levels.Separator.first p k.val := by
  by_cases last : k.val = M+1
  · refine ⟨k,?_⟩
    ext x
    simp [part,Levels.Separator.mem_first,last,(p x).isLt]
  let j : User M := ⟨k.val,by omega⟩
  let v := p.symm j
  refine ⟨v.castSucc,?_⟩
  have lt : v.castSucc.val ≠ M+1 := ne_of_lt v.isLt
  have e : (⟨v.castSucc.val % (M+1),Nat.mod_lt _ (Nat.succ_pos _)⟩ : User M) = v :=
    Fin.ext (Nat.mod_eq_of_lt v.isLt)
  ext x
  rw [part,mem_filter,and_iff_right (mem_univ _),or_iff_right lt,e,Levels.Separator.mem_first]
  change u (p x) < u (p (p.symm j)) ↔ p x < j
  rw [p.apply_symm_apply,u.lt_iff_lt]

theorem abundant {M n : Nat} (X Y : Finset (User M)) (free : Disjoint X Y)
    (big : 2*((M+1)*(M+1)) ≤ n) :
    Fintype.card (User M → Fin n) ≤ (2 * Levels.Separator.fee X Y) *
      (Finset.univ.filter (fun v : User M → Fin n ↦
        ∃ a : Fin (M+2), X ⊆ part v a ∧ Disjoint (part v a) Y)).card := by
  let labels := (univ : Finset (Fin n)).powersetCard (M+1)
  let orders := Levels.Separator.orders (X ∪ Y) X
  let embed (s : ↥labels) : User M ↪o Fin n := s.val.orderEmbOfFin (mem_powersetCard.mp s.property).2
  let assign (w : ↥labels × Levels.Separator.Order M) : User M → Fin n := embed w.1 ∘ w.2
  have values (s : ↥labels) (p : Levels.Separator.Order M) :
      Set.range (assign (s,p)) = ↑s.val :=
    (p.surjective.range_comp (embed s)).trans (range_orderEmbOfFin _ _)
  have inj : Function.Injective assign := by
    rintro ⟨s,p⟩ ⟨t,r⟩ eq
    have same : s = t := Subtype.ext (Finset.coe_injective (by rw [← values s p,← values t r,eq]))
    subst t
    have matchOrder : p = r := Equiv.ext fun x ↦ (embed s).injective (congrFun eq x)
    rw [matchOrder]
  have count : Levels.Separator.fee X Y * orders.card = (M+1).factorial := by
    simpa only [orders,Levels.Separator.fee,card_union_of_disjoint free,Levels.Separator.Order,
      User,Fintype.card_perm,Fintype.card_fin] using
      (Levels.Separator.count (T := X ∪ Y) (A := X) subset_union_left)
  calc
    Fintype.card (User M → Fin n) = n^(M+1) := by rw [Fintype.card_fun]; simp [User]
    _ ≤ 2 * n.descFactorial (M+1) := half big
    _ = (2 * Levels.Separator.fee X Y) * (labels.attach ×ˢ orders).card := by
      rw [Nat.descFactorial_eq_factorial_mul_choose,← count,card_product,card_attach]
      simp only [labels,card_powersetCard,card_univ,Fintype.card_fin]
      ring
    _ ≤ _ := by
      apply Nat.mul_le_mul_left
      refine card_le_card_of_injOn assign ?_ inj.injOn
      rintro ⟨s,p⟩ accepted
      have sep : p ∈ orders := (mem_product.mp accepted).2
      obtain ⟨k,eq⟩ := Levels.Separator.mem_orders.mp sep
      obtain ⟨a,cut⟩ := ranked_prefix (embed s) p k
      refine mem_filter.mpr ⟨mem_univ _,a,(Levels.Separator.of_inter free).mp ?_⟩
      change (X ∪ Y) ∩ part (embed s ∘ p) a = X
      rwa [cut]

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Ranking
