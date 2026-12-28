import Scratch.BeeKEMPPT.Research.global.IndexTime

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.Indexed

open IdealSecret PPT PPT.Frontier Cslib Cslib.Probability Turing.MultiTapeTM
open ComputableInPolyTime Finset
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Live.Wide.Select.Lottery.AddressSampler (rank)
open scoped BigOperators NNReal ENNReal

def count (q : ℕ) := dyadicSize (q+2) * dyadicSize (q+2)

theorem hit {q i : ℕ} (hi : i ≤ q + 2) :
    ∃ x : Bits (digits q), ofBits (List.ofFn x) = i := by
  let j : Fin (2^(digits q)) := ⟨i,hi.trans_lt (lt_dyadicSize (q+2))⟩
  refine ⟨(rank _).symm j,?_⟩
  rw [rank_word,Equiv.apply_symm_apply]

theorem joint_bound {α β : Type} [Fintype α] [Fintype β] (f : α → β → ℝ)
    (x : α) (y : β) :
    (f x y)^2 ≤ ((Fintype.card α * Fintype.card β : ℕ) : ℝ) *
      (𝔼 u : α, 𝔼 v : β, (f u v)^2) := by
  let g := fun t : α × β => (f t.1 t.2)^2
  have bound := single_le_sum (s := univ) (f := g)
    (fun j _ => sq_nonneg (f j.1 j.2)) (mem_univ (x,y))
  rw [← Fintype.card_mul_expect, uniform_product g, Fintype.card_prod] at bound
  exact bound

theorem entry (q : ℕ) (f : ℕ → ℕ → ℝ) {k i : ℕ}
    (hk : 1 ≤ k) (upper : k ≤ q+2) (hi : i ≤ q) :
    (f k i)^2 ≤ (count q : ℝ) * (𝔼 x : Bits (digits q), 𝔼 y : Bits (digits q),
      f (window q (List.ofFn x)) (slot q (List.ofFn y)) ^ 2) := by
  obtain ⟨x,hx⟩ := hit (q := q) (i := k-1) (by omega)
  obtain ⟨y,hy⟩ := hit (q := q) (i := i) (by omega)
  have xk : window q (List.ofFn x) = k := by
    rw [window,hx,min_eq_right (by omega),Nat.sub_add_cancel hk]
  have yi : slot q (List.ofFn y) = i := by rw [slot,hy,min_eq_right hi]
  have h := joint_bound (fun u v : Bits (digits q) =>
    f (window q (List.ofFn u)) (slot q (List.ofFn v))) x y
  rw [xk, yi, IdealSecret.card] at h
  exact h

variable {P : ℕ → Suite} {bits m q r D N L : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    {σ : Type} {s : σ ↪ Word} {A : Family σ}

theorem count_poly (hq : ComputableInPolyTime q encUnary encUnary) :
    PolynomiallyBounded (fun z => count (q z)) := by
  have h := dyadicSize_polynomiallyBounded.comp (unary_add' hq (.const 2)).polynomiallyBounded
  exact h.mul h

theorem each (p : Inputs S W m q r) (D N L : ℕ → ℕ) (A : Family σ)
    (hd : ∀ z, 0 < N z → 0 < D z)
    (small : Cslib.Crypto.Negligible (fun z => ‖Projection.mean S W D N
      (calibrate p D N L A) (size S D N q L) z (hd z)‖₊)) :
    ∃ ε : ℕ → ℝ≥0, Cslib.Crypto.Negligible ε ∧
      ∀ z k i, 1 ≤ k → k ≤ q z+2 → i ≤ q z →
        ‖Projection.mean S W D N (A k i) L z (hd z)‖₊ ≤ ε z := by
  refine ⟨_,(small.polynomiallyBounded_mul (count_poly p.size.queries)).sqrt,?_⟩
  intro z k i hk upper hi
  apply NNReal.le_sqrt_iff_sq_le.mpr
  rw [← NNReal.coe_le_coe, NNReal.coe_pow, NNReal.coe_mul, NNReal.coe_natCast,
    coe_nnNorm, coe_nnNorm, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _))
  rw [square p D N L A z (hd z)]
  exact entry (q z) (fun w j => Projection.mean S W D N (A w j) L z (hd z)) hk upper hi

end Proofs.BeeKEM.Security.ScalarTransfer.Product.Indexed
