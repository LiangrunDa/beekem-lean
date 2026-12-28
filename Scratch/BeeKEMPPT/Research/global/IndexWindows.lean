import Scratch.BeeKEMPPT.Research.global.IndexLimit
import Proofs.BeeKEM.Security.ResidualClose

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.Indexed

open IdealSecret PPT PPT.Frontier Cslib Turing.MultiTapeTM ComputableInPolyTime Finset
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Live.Wide.Select.Residual (magnitude)
open Oracle.RandomBits (clipped clipped_pos clipped_le)
open scoped BigOperators NNReal ENNReal

variable {P : ℕ → Suite} {bits m q r D N L : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    {σ : Type} {s : σ ↪ Word} {A : Family σ}

def total (S : Setup P bits) (W : Wire P) (D N q L : ℕ → ℕ) (A : Family σ)
    (hd : ∀ z, 0 < N z → 0 < D z) (z k : ℕ) : ℝ :=
  ∑ i : Live.Wide.Slot (q z), Projection.mean S W D N (A k i.val) L z (hd z)

theorem windows (p : Inputs S W m q r) (D N L : ℕ → ℕ) (A : Family σ)
    (hd : ∀ z, 0 < N z → 0 < D z)
    (small : Cslib.Crypto.Negligible (fun z => ‖Projection.mean S W D N
      (calibrate p D N L A) (size S D N q L) z (hd z)‖₊)) :
    WindowSmall q (fun z k => |total S W D N q L A hd z k|) := by
  obtain ⟨ε,hε,bound⟩ := each p D N L A hd small
  have hq := (unary_add' p.size.queries (.const 1)).polynomiallyBounded
  have h := (PPT.negligible_iff _).mp (hε.polynomiallyBounded_mul hq)
  refine ⟨fun z => (((q z+1 : ℕ) : ℝ≥0) * ε z : ℝ≥0),?_,?_⟩
  · simpa only [ENNReal.coe_nnreal_eq] using h
  intro z k hk upper
  unfold total
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (g := fun _ => (ε z : ℝ)) ?_).trans_eq ?_
  · intro i _
    have e := NNReal.coe_le_coe.mpr (bound z k i.val hk upper (Nat.le_of_lt_succ i.isLt))
    simpa only [coe_nnNorm, Real.norm_eq_abs] using e
  simp only [sum_const, card_univ, Live.Wide.Slot, Fintype.card_fin, nsmul_eq_mul,
    NNReal.coe_mul, NNReal.coe_natCast]

theorem positives (p : Inputs S W m q r) (D N L : ℕ → ℕ) (A : Family σ)
    (hd : ∀ z, 0 < N z → 0 < D z)
    (small : Cslib.Crypto.Negligible (fun z => ‖Projection.mean S W D N
      (calibrate p D N L A) (size S D N q L) z (hd z)‖₊)) :
    UniformSmall (magnitude (fun z k => total S W D N q L A hd z (clipped q z k))) := by
  obtain ⟨ε,hε,bound⟩ := windows p D N L A hd small
  exact ⟨_,hε, fun z k hk => ENNReal.ofReal_le_ofReal
    (bound z _ (clipped_pos q z hk) (clipped_le q z k))⟩

theorem of_single (p : Inputs S W m q r)
    (hD : ComputableInPolyTime D encUnary encUnary)
    (hN : ComputableInPolyTime N encUnary encUnary)
    (hL : ComputableInPolyTime L encUnary encUnary)
    (hd : ∀ z, 0 < N z → 0 < D z) (hA : Time s A)
    (single : ∀ {τ : Type} {e : τ ↪ Word} {B : Projection.Stages τ} {u : ℕ → ℕ},
      Projection.Time e B → ComputableInPolyTime u encUnary encUnary →
      Cslib.Crypto.Negligible (fun z => ‖Projection.mean S W D N B u z (hd z)‖₊)) :
    UniformSmall (magnitude (fun z k => total S W D N q L A hd z (clipped q z k))) :=
  positives p D N L A hd (single (calibrate_time p hA hD hN hL) (size_time p hD hN hL))

end Proofs.BeeKEM.Security.ScalarTransfer.Product.Indexed
