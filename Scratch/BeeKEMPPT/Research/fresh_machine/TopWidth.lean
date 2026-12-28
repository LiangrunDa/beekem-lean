module

public import Proofs.BeeKEM.PPT.Scalar.Observation
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

namespace Proofs.BeeKEM.Security.ScalarTransfer.Record.TopWidth

open IdealSecret Finset PPT
open scoped BigOperators Classical

variable {T J : Type} [Fintype T]

def coll (a : T → J) : ℝ :=
  𝔼 i, 𝔼 j, if a j = a i then (1 : ℝ) else 0

theorem atom (a : T → J) (b : J) :
    (𝔼 i, if a i = b then (1 : ℝ) else 0) ≤ Real.sqrt (coll a) := by
  apply Real.le_sqrt_of_sq_le
  rw [pow_two, expect_mul_expect]
  refine expect_le_expect fun i _ => expect_le_expect fun j _ => ?_
  split_ifs <;> norm_num
  grind

def short (d : ℕ) : Finset Word :=
  (range (d+1)).biUnion fun n => univ.image (fun x : Bits n => List.ofFn x)

theorem short_card (d : ℕ) : #(short d) ≤ (d+1) * 2^d := by
  have h (n : ℕ) (hn : n ∈ range (d+1)) :
      #(univ.image (fun x : Bits n => List.ofFn x)) ≤ 2^d := by
    refine card_image_le.trans ?_
    simp only [card_univ, Bits, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact Nat.pow_le_pow_right (by decide) (Nat.lt_succ_iff.mp (mem_range.mp hn))
  simpa only [sum_const, smul_eq_mul, card_range, short] using!
    (card_biUnion_le (s := range (d+1)) (t := fun n =>
      univ.image (fun x : Bits n => List.ofFn x))).trans (sum_le_sum h)

theorem short_mem (d : ℕ) (w : Word) (h : w.length ≤ d) : w ∈ short d := by
  exact mem_biUnion.mpr ⟨w.length,mem_range.mpr (Nat.lt_succ_of_le h),
    mem_image.mpr ⟨w.get,mem_univ _,List.ofFn_get w⟩⟩

variable {P : Suite}

theorem short_cipher (encode : P.CT ↪ Word) (a : T → P.SK) (key : P.DK)
    (coin : P.Coins) (d : ℕ) :
    (𝔼 i, if (encode (P.enc key (a i) coin)).length ≤ d then (1 : ℝ) else 0) ≤
      (𝔼 i, if P.dec key (P.enc key (a i) coin) = some (a i) then (0 : ℝ) else 1) +
        (((d+1) * 2^d : ℕ) : ℝ) * Real.sqrt (coll a) := by
  let c := fun i => P.enc key (a i) coin
  let C := (univ.image c).filter (fun u => (encode u).length ≤ d)
  have card : #C ≤ (d+1) * 2^d := by
    refine le_trans ?_ (short_card d)
    rw [← card_image_of_injective C encode.injective]
    refine card_le_card fun w hw => ?_
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hw
    exact short_mem _ _ (mem_filter.mp hu).2
  let v := fun i u => if some (a i) = P.dec key u then (1 : ℝ) else 0
  have point (i : T) :
      (if (encode (c i)).length ≤ d then (1 : ℝ) else 0) ≤
        (if P.dec key (c i) = some (a i) then (0 : ℝ) else 1) + ∑ u ∈ C, v i u := by
    have good (u : P.CT) (_ : u ∈ C) : 0 ≤ v i u := by unfold v; split <;> norm_num
    have nonneg := sum_nonneg good
    split_ifs with small ok
    · have mem : c i ∈ C := mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _), small⟩
      simpa [v, ok] using single_le_sum good mem
    · exact le_add_of_nonneg_right nonneg
    · exact le_add_of_nonneg_right nonneg
    · exact add_nonneg zero_le_one nonneg
  have upper (u : P.CT) : (𝔼 i, v i u) ≤ Real.sqrt (coll a) := by
    have b := atom (fun j => some (a j)) (P.dec key u)
    simp only [coll, Option.some.injEq] at b
    unfold coll
    refine le_trans ?_ b
    refine expect_le_expect fun j _ => ?_
    unfold v
    split_ifs <;> exact le_rfl
  have bound := expect_le_expect (s := univ) fun i _ => point i
  rw [expect_add_distrib, expect_sum_comm] at bound
  refine bound.trans (add_le_add le_rfl ?_)
  refine (sum_le_sum (s := C) (fun u _ => upper u)).trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card) (Real.sqrt_nonneg _)

variable {b : ℕ} (pair : T → P.PK × P.SK) (enc : P.DK → Bits b) (j : Fin b)

def agree (v w : Bits b) : ℝ := if v j = w j then 1 else -1

theorem fair (w : Bits b) : (𝔼 v, agree j v w) = 0 := by
  let f := fun v => agree j v w
  let e := translate (fun _ : Fin b => true)
  have neg (v : Bits b) : f (e v) = -f v := by
    simp only [f, e, translate, Equiv.coe_fn_mk, agree, add]
    have aux (x y : Bool) : (if (true ^^ x) = y then (1 : ℝ) else -1) =
        -(if x = y then (1 : ℝ) else -1) := by
      cases x <;> cases y <;> norm_num
    exact aux (v j) (w j)
  have h := Fintype.expect_equiv e (fun v => f (e v)) f (fun _ => rfl)
  simp_rw [neg, expect_neg_distrib] at h
  change (𝔼 v, f v) = 0
  linarith

def check (m q : P.PK) (v : Bits b) (s t : T) : ℝ :=
  agree j v (enc (P.share q (pair s).2)) *
    agree j (enc (P.share m (pair t).2)) (enc (P.share (pair t).1 (pair s).2))

omit [Fintype T] in
theorem fair_check (m q : P.PK) (s t : T) :
    (𝔼 v, check pair enc j m q v s t) = 0 := by
  simp only [check, ← expect_mul, fair, zero_mul]

variable [Nonempty T]

omit [Nonempty T] in
theorem conditional_square (K : Keys P) (ok : ∀ i, K.sk (pair i).1 = (pair i).2)
    (m s : T) :
    (𝔼 q, 𝔼 t, check pair enc j (pair m).1 (pair q).1
        (enc (P.share (pair q).1 (pair m).2)) s t) =
    (𝔼 q, agree j (enc (P.share (pair q).1 (pair m).2))
        (enc (P.share (pair q).1 (pair s).2)))^2 := by
  have sym (t : T) : P.share (pair m).1 (pair t).2 = P.share (pair t).1 (pair m).2 := by
    rw [← ok t, ← ok m, K.symmetry]
  simp_rw [check, sym, pow_two, expect_mul_expect]

theorem collision_bound (K : Keys P) (ok : ∀ i, K.sk (pair i).1 = (pair i).2) :
    coll (fun i => (pair i).2) ≤
    𝔼 m, 𝔼 s, 𝔼 q, 𝔼 t, check pair enc j (pair m).1 (pair q).1
      (enc (P.share (pair q).1 (pair m).2)) s t := by
  refine expect_le_expect fun m _ => expect_le_expect fun s _ => ?_
  rw [conditional_square pair enc j K ok]
  split
  · rename_i eq
    simp [agree, eq]
  · exact sq_nonneg _

end Proofs.BeeKEM.Security.ScalarTransfer.Record.TopWidth
end
