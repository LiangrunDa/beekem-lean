import Scratch.BeeKEMPPT.RootTransfer

noncomputable section
namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.RootScope

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open Live Live.Wide Live.Wide.Select
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Lottery.Retry (mean mean_const)
open Lottery.AddressSampler (rank)
open ConditionalHKR (tape trial gap energy conditional_square)
open Copies (pairAt toss_mean)
open Tally (point)
open scoped NNReal

variable {P : ℕ → Suite} {bits m q r : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
  (p : Inputs S W m q r)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK]

include p in
theorem joint (hk : HKR S W) (out : Root S W)
    (f : PPT.Reader) (hf : ConditionalHKR.Fast f) :
    ∃ ε : ℕ → ℝ≥0, Cslib.Crypto.Negligible ε ∧
      ∀ z, |mean fun i ↦ gap S W f z i (message S z (pairAt S z i).2)| ≤ (ε z : ℝ) := by
  obtain ⟨a,ha,h1⟩ := transfer p out f hf true
  obtain ⟨b,hb,h2⟩ := transfer p out f hf false
  obtain ⟨c,hc,h3⟩ := conditional_square p hk p.size.secret hf
  refine ⟨_,(ha.add hb).add hc.sqrt,fun z ↦ ?_⟩
  have pos : 0 < 2 ^ bits z := by positivity
  have e := average_gap p f true z
  simp only [ite_true,mean_const pos] at e
  have bd : |value p f false true z - value p f false false z| ≤ ((c z).sqrt : ℝ) := by
    rw [average_gap]
    simp only [Bool.false_eq_true,ite_false]
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs,← NNReal.coe_pow, NNReal.sq_sqrt, h3]
    exact average_energy _ _ _ _
  rw [← e]
  simp only [Pi.add_apply,NNReal.coe_add,h1,h2]
  have h := abs_sub_le (value p f true true z) (value p f false true z) (value p f true false z)
  have g := abs_sub_le (value p f false true z) (value p f false false z) (value p f true false z)
  rw [abs_sub_comm (value p f false false z) (value p f true false z)] at g
  linarith

include p in
theorem width (hk : HKR S W) (out : Root S W) : ∀ᶠ z in Filter.atTop, bits z = 0 := by
  have hf : ConditionalHKR.ReplyFast Prod.snd := ComputableInPolyTime.snd _ _
  obtain ⟨ε,hε,s⟩ := joint p hk out _ (ConditionalHKR.agrees_fast p hf)
  obtain ⟨n,b⟩ := (Cslib.Crypto.negligible_iff ε).mp hε 0 (1/2) (by norm_num)
  refine Filter.eventually_atTop.mpr ⟨n,fun z hz ↦ ?_⟩
  have ht : (ε z : ℝ) < 1/2 := by
    have h : ε z < 1/2 := by simpa only [pow_zero,one_mul] using b z hz
    exact_mod_cast h
  have pos : 0 < 2 ^ (S.pairs z).length := by positivity
  have e (i : Fin (2 ^ (S.pairs z).length)) :
      gap S W (ConditionalHKR.agrees p Prod.snd) z i (message S z (pairAt S z i).2) =
        1 - 1 / 2 ^ bits z := ConditionalHKR.agrees_gap p _ z i _ rfl
  have g := s z
  simp only [e,mean_const pos] at g
  by_contra h
  have le : (2 : ℝ) ≤ 2 ^ bits z := by
    exact (show (2 : ℝ) = 2 ^ 1 by norm_num).le.trans
      (pow_le_pow_right₀ (by norm_num) (Nat.one_le_iff_ne_zero.mpr h))
  linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) le,
    le_abs_self (1 - 1 / 2 ^ bits z : ℝ)]

omit [∀ z, MeasurableSingletonClass (P z).DK] in
theorem zero_laws (S : Setup P bits) (W : Wire P) (z : ℕ) (hz : bits z = 0) :
    rootLaw S (W.rootInput bits frame) true z = rootLaw S (W.rootInput bits frame) false z := by
  have eq (x y : Fin (bits z) → Bool) : x = y := by
    funext i
    have h := i.isLt
    omega
  unfold rootLaw
  simp only [ite_true,Bool.false_eq_true,ite_false]
  congr 1
  funext i
  rw [eq (S.e z i.1.2) i.2]

omit [∀ z, MeasurableSingletonClass (P z).DK] in
theorem root_of_zero (zero : ∀ᶠ z in Filter.atTop, bits z = 0) : Root S W := by
  intro d _
  apply (Cslib.Crypto.negligible_iff _).mpr
  intro k δ pos
  obtain ⟨n,h⟩ := Filter.eventually_atTop.mp zero
  refine ⟨n,fun z hz ↦ ?_⟩
  simpa only [zero_laws S W z (h z hz),Cslib.Crypto.Game.advantage_self,mul_zero] using pos

include p in
theorem root_iff (hk : HKR S W) :
    Root S W ↔ ∀ᶠ z in Filter.atTop, bits z = 0 :=
  ⟨width p hk,root_of_zero⟩

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.RootScope
