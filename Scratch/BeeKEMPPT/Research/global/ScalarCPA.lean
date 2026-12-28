import Scratch.BeeKEMPPT.Research.global.ScalarSampling

noncomputable section

namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.Slice

open IdealSecret PPT PPT.Frontier Cslib Cslib.Crypto Cslib.Probability
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Cslib.Probability.PMF (uniformOfFintype)
open Turing.MultiTapeTM

variable {σ : Type} {R : ℕ → Suite} {bits copies : ℕ → ℕ}
    (S : Setup R bits) (H : ∀ z, Payload (R z) (copies z) (bits z)) (W : Wire R)

def trial (z : ℕ) (A : Stage σ) (l : ℕ) : PMF Bool :=
  (A.choose []).eval.bind fun p =>
    if PPT.valid (setup S H) z p.1.msg₀ && PPT.valid (setup S H) z p.1.msg₁
    then hybrid S H W z A p l
    else PMF.pure false

def average (n : ℕ) (f : ℕ → PMF Bool) (dir : Bool) : PMF Bool :=
  (uniformOfFintype (Fin (dyadicSize n))).bind fun i =>
    if i.val < n + 1 then f (step i.val dir) else PMF.pure false

theorem average_law {S : Setup R bits} {W : Wire R} {C : PPT.Local}
    (ok : EncryptCorrect S W C) (z : ℕ) (A : ℕ → Stage σ) (dir : Bool) :
    compared S H z (drawCipher S C z) (A z) (finish S copies C A z) dir =
      average (copies z) (trial S H W z (A z)) dir := by
  unfold compared average
  rw [PMF.bind_comm]
  congr 1
  funext i
  by_cases hi : i.val < copies z + 1
  · rw [ite_eq_left hi]
    unfold trial
    congr 1
    funext p
    simp only [decide_eq_true hi, Bool.true_and]
    split
    · rename_i both
      obtain ⟨h₀,h₁⟩ := Bool.and_eq_true _ _ |>.mp both
      simpa only [index_fin] using
        adjacent H ok A p h₀ h₁ (finSuccEquiv _ ⟨i.val,hi⟩) dir
    · rfl
  simp [hi]

section Endpoints

variable [∀ z, MeasurableSpace (R z).PK] [∀ z, MeasurableSpace (R z).SK]

theorem start (z : ℕ) (A : Stage σ) :
    trial S H W z A 0 =
      play (PPT.valid (setup S H) z) (PPT.encrypt (setup S H) (wire S H W).ciphertext z) A false := by
  unfold trial play
  congr 1
  funext p
  split
  · rw [encrypt_law, PMF.bind_map]
    have e : mixed S H z p.1 0 = unpack (setup S H) z p.1.msg₀ := by
      funext j
      exact ite_eq_left (Nat.zero_le _)
    unfold hybrid
    rw [e]
    rfl
  · rfl

theorem stop (z : ℕ) (A : Stage σ) :
    trial S H W z A (copies z+1) =
      play (PPT.valid (setup S H) z) (PPT.encrypt (setup S H) (wire S H W).ciphertext z) A true := by
  unfold trial play
  congr 1
  funext p
  split
  · rw [encrypt_law, PMF.bind_map]
    have e : mixed S H z p.1 (copies z+1) = unpack (setup S H) z p.1.msg₁ := by
      funext j
      exact ite_eq_right (Nat.not_le_of_lt (index_lt j))
    unfold hybrid
    rw [e]
    rfl
  · rfl

end Endpoints

open Finset
open scoped NNReal

theorem padded (n : ℕ) (f : ℕ → ℝ) (g : ℝ) :
    (∑ i : Fin (dyadicSize n), ((if i.val < n+1 then f (i.val+1) else g) -
      (if i.val < n+1 then f i.val else g))) = f (n+1) - f 0 := by
  let u (j : ℕ) := (if j < n+1 then f (j+1) else g) - (if j < n+1 then f j else g)
  calc
    _ = ∑ j ∈ range (dyadicSize n), u j := Fin.sum_univ_eq_sum_range u _
    _ = ∑ j ∈ range (n+1), u j := by
      symm
      refine sum_subset (range_mono (lt_dyadicSize n)) fun j _ hj => ?_
      simp only [u, ite_eq_right (show ¬ j < n+1 from mt mem_range.mpr hj), sub_self]
    _ = ∑ j ∈ range (n+1), (f (j+1) - f j) := by
      refine sum_congr rfl fun j hj => ?_
      simp only [u, ite_eq_left (mem_range.mp hj)]
    _ = _ := sum_range_sub f (n+1)

theorem pite (P : Prop) [Decidable P] (a b : PMF Bool) :
    ((if P then a else b) true).toReal = if P then (a true).toReal else (b true).toReal := by
  split <;> rfl

theorem gap (n : ℕ) (f : ℕ → PMF Bool) :
    Cslib.Crypto.Game.advantage (average n f true) (average n f false) =
      Cslib.Crypto.Game.advantage (f (n+1)) (f 0) / dyadicSize n := by
  apply NNReal.eq
  rw [Cslib.Crypto.Game.coe_advantage, NNReal.coe_div, Cslib.Crypto.Game.coe_advantage]
  simp only [average, Cslib.Crypto.Game.succProbability_uniform, NNReal.coe_div, NNReal.coe_sum,
    NNReal.coe_natCast, Cslib.Crypto.Game.coe_succProbability, Fintype.card_fin, ← sub_div,
    ← sum_sub_distrib, step, Bool.false_eq_true, ite_true, ite_false, pite]
  rw [padded n (fun j => (f j true).toReal), abs_div, abs_of_nonneg (show (0 : ℝ) ≤ dyadicSize n from Nat.cast_nonneg _)]

variable {S W} {m q r : ℕ → ℕ}
  [∀ z, MeasurableSpace (R z).PK] [∀ z, MeasurableSpace (R z).SK]
  [∀ z, MeasurableSpace (R z).DK] [∀ z, MeasurableSpace (R z).Coins]
  [∀ z, Countable (R z).Coins] [∀ z, MeasurableSingletonClass (R z).DK]
  [∀ z, MeasurableSingletonClass (R z).Coins]

theorem singleCPA (p : Inputs S W m q r) (se : SingleCPA S W)
    (hn : ComputableInPolyTime copies encUnary encUnary) :
    SingleCPA (setup S H) (wire S H W) := by
  intro σ state A hA
  have small := single S H p se hn hA (finish_time p hn hA)
  have scaled := small.polynomiallyBounded_mul
    (dyadicSize_polynomiallyBounded.comp hn.polynomiallyBounded)
  convert scaled using 1
  funext z
  have pos : (0 : ℝ≥0) < dyadicSize (copies z) := by exact_mod_cast dyadicSize_pos _
  dsimp only [Function.comp_apply]
  rw [average_law H p.good.encrypt, average_law H p.good.encrypt, gap,
    mul_div_cancel₀ _ pos.ne', start, stop]

end Proofs.BeeKEM.Security.ScalarTransfer.Product.Slice
