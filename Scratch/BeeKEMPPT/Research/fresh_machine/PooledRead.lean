module

public import Scratch.BeeKEMPPT.Research.fresh_machine.PooledPrice

@[expose] public section

namespace BeeKEM.GateFlow

open Finset Function Real

noncomputable section

theorem level_range (f : ℕ → Potential) (d n : ℕ) :
    (∑ i ∈ range n, levelMean (f i) d) =
      levelMean (fun w ↦ ∑ i ∈ range n, f i w) d := by
  induction n with
  | zero => simp [levelMean,suffix_const]
  | succ n ih => simp only [sum_range_succ,ih,level_addition]

def pooledFee (n : ℕ) (C : ℕ → Potential) (e : Potential) (s : ℝ) (w : Path) :=
  2*(∑ i ∈ range n, C i w) + (e w+n*s^2)/s

theorem rows_fee (n : ℕ) (C D : ℕ → Potential) (e : Potential) (s : ℝ)
    (h : ∀ w : Path, w.length = n → (∑ i ∈ range n, D i w) = e w) :
    (∑ i ∈ range n, levelMean (comparisonFee (C i) (D i) s) n) ≤
      levelMean (pooledFee n C e s) n := by
  rw [level_range (fun i ↦ comparisonFee (C i) (D i) s)]
  refine level_order _ _ _ ?_
  intro w hw
  simp only [comparisonFee,pooledFee,div_eq_mul_inv,sum_add_distrib,← sum_mul,← mul_sum,
    sum_const,card_range,nsmul_eq_mul,h w hw]
  exact le_rfl

variable {K L A E : Type} [Fintype K] [DecidableEq K] [Nonempty K]
  [LinearOrder L] [Fintype L] [Fintype A] [DecidableEq A]
  [Fintype E] [DecidableEq E] [Nonempty E]

theorem pooled_read (n : ℕ) (S : Potential) (F C : ℕ → Potential)
    (g : Path → L → (L → E) → A) (P : Path → ℕ → (L → E) → ℝ)
    (code : Path → (L → E) → K) (a : ℕ → Path → K → ℝ) {s t ε : ℝ}
    (hs : 0 < s) (ht : 0 ≤ t)
    (score : ∀ i < n, Oriented n i S (F i) ε)
    (prior : ∀ w : Path, w.length = n → PriorContext (g w))
    (rows : ∀ w : Path, w.length = n → ∀ i < n, Dist (P w i))
    (unit : ∀ i < n, ∀ p : Path, p.length = i → ∀ k, |a i p k| ≤ 1)
    (link : ∀ i < n, ∀ p : Path, p.length = i → ∀ w : Path, w.length = n → Follows p w →
      CircuitCost (F i w) (meanOf (P w i) (a i p ∘ code w)) (C i w)) :
    n*t*(ε*levelMean S n) ≤ log (Fintype.card K) + n*(t^2/2) +
      t * levelMean (pooledFee n C (fun w ↦ excess (range n) (P w) (g w)) s) n := by
  let Q := fun w ↦ pooledLaw (combined (range n) (P w)) (g w)
  let D : ℕ → Potential := fun i w ↦ divergence (P w i) (Q w)
  have nn (w : Path) (hw : w.length = n) (i : ℕ) (hi : i ∈ range n) :
      ∀ x, 0 ≤ P w i x := (rows w hw i (mem_range.mp hi)).1
  have whole (w : Path) (hw : w.length = n) : Dist (Q w) :=
    pooled_law (combined_nn (nn w hw)) (prior w hw)
  have budget := rows_fee n C D (fun w ↦ excess (range n) (P w) (g w)) s
    (fun w hw ↦ fitted_excess (nn w hw) (g w))
  refine (projected_read n S F C D Q code a hs ht score whole unit ?_).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left budget ht))
  intro i hi p hp w hw u
  exact ⟨P w i,rows w hw i hi,pooled_support (nn w hw) (g w) (mem_range.mpr hi),
    le_rfl,link i hi p hp w hw u⟩

end
end BeeKEM.GateFlow
