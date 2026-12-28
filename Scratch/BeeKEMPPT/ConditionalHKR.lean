import Proofs.BeeKEM.PPT.Frontier.GaugeScore
import CslibFrontier.Tactic.RealizePPT

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.ConditionalHKR

open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Lottery.Retry (mean mean_const)
open Lottery.AddressSampler (rank)
open Copies (pairAt toss_mean)
open Tally (point)
open scoped NNReal

variable {P : Nat → Suite} {bits m q r N : Nat → Nat} {S : Setup P bits} {W : Wire P}

abbrev Fast (f : PPT.Reader) :=
  ComputableInPolyTime f (encProd (encProd encUnary encBits) encBits) encBool

noncomputable def repeatTest (p : Inputs S W m q r) (N : Nat → Nat) (f : PPT.Reader)
    (z : Nat) (w : Word) : ProbComp Bool := do
  let a ← BitString.sampleList (N z)
  let t ← BitString.sampleList (S.pairs z).length
  let u ← BitString.sampleList (bits z)
  let x := left (left w)
  let v := p.program.pair (z,t)
  let out := if f ((z,w),a) then p.program.share (z,x,v.2) else u
  return f ((z,pair (pair x v.1) out),a)

theorem repeat_fast (p : Inputs S W m q r) {f : PPT.Reader}
    (n : ComputableInPolyTime N encUnary encUnary) (hf : Fast f) :
    IsPPT encBool (repeatTest p N f) := by
  have ps := p.size.pairs
  have bs := p.size.secret
  have kp := p.good.time.pair
  have sh := p.good.time.share
  unfold Fast at hf
  unfold repeatTest
  realize_ppt

def tape {n : Nat} (i : Fin (2 ^ n)) : Word := List.ofFn ((rank n).symm i)

def trial (S : Setup P bits) (W : Wire P) (f : PPT.Reader) (z : Nat)
    (i : Fin (2 ^ (S.pairs z).length)) (a : Word) (b : Bool)
    (j : Fin (2 ^ (S.pairs z).length)) (k : Fin (2 ^ bits z)) : Bool :=
  let x := (pairAt S z i).1
  let y := (pairAt S z j).1
  let out := if b then List.ofFn (S.enc z ((P z).share x (pairAt S z j).2)) else tape k
  f ((z,pair (pair (W.pk z x) (W.pk z y)) out),a)

noncomputable def gap (S : Setup P bits) (W : Wire P) (f : PPT.Reader) (z : Nat)
    (i : Fin (2 ^ (S.pairs z).length)) (a : Word) : ℝ :=
  (mean fun j ↦ mean fun k ↦ point (trial S W f z i a true j k)) -
  (mean fun j ↦ mean fun k ↦ point (trial S W f z i a false j k))

noncomputable def energy (S : Setup P bits) (W : Wire P) (N : Nat → Nat)
    (f : PPT.Reader) (z : Nat) : ℝ :=
  mean fun i ↦ mean fun t : Fin (2 ^ N z) ↦ (gap S W f z i (tape t)) ^ 2

private theorem exchange (S : Setup P bits) (z : Nat) (i j : Fin (2 ^ (S.pairs z).length)) :
    (P z).share (pairAt S z j).1 (pairAt S z i).2 =
    (P z).share (pairAt S z i).1 (pairAt S z j).2 := by
  unfold pairAt
  rw [← S.pointwise z, ← S.pointwise z, (S.K z).symmetry]

private noncomputable def accept (p : Inputs S W m q r) (N : Nat → Nat)
    (f : PPT.Reader) (b : Bool) (z : Nat) :=
  ((drawKey S p.program b z >>= repeatTest p N f z).eval true).toReal

private theorem expand (p : Inputs S W m q r) (N : Nat → Nat)
    (f : PPT.Reader) (b : Bool) (z : Nat) :
    accept p N f b z = mean fun i ↦ mean fun j ↦ mean fun k ↦
      mean fun t : Fin (2 ^ N z) ↦ mean fun l ↦ mean fun y ↦
        point (trial S W f z i (tape t) (trial S W f z i (tape t) b j k) l y) := by
  simp only [accept, ProbComp.eval_bind, draw_key_law, sampleKey, PMF.bind_bind, PMF.bind_map,
    Function.comp_apply, repeatTest, BitString.eval_sampleList, ← toss_eq, ProbComp.eval_pure,
    toss_mean, p.good.keys z, p.good.share z, left, unpair_frame, trial, pair, tape, point,
    PMF.pure_apply, apply_ite ENNReal.toReal, ENNReal.toReal_zero, ENNReal.toReal_one]
  refine congrArg mean (funext fun i ↦ congrArg mean (funext fun j ↦ ?_))
  have eq := exchange S z i j
  unfold pairAt at eq
  simp only [pairAt,eq,Bool.true_eq]
  rfl

private theorem bool_square {u v : Nat} (a : Bool → Fin u → Fin v → Bool) :
    let p (b : Bool) := mean fun j ↦ mean fun k ↦ point (a b j k)
    (mean fun j ↦ mean fun k ↦ p (a true j k)) -
    (mean fun j ↦ mean fun k ↦ p (a false j k)) = (p true - p false)^2 := by
  intro p
  have eq (j : Fin u) (k : Fin v) :
      p (a true j k) - p (a false j k) =
        (point (a true j k) - point (a false j k)) * (p true - p false) := by
    cases a true j k <;> cases a false j k <;> simp [point]
  have sub {n : Nat} (x y : Fin n → ℝ) :
      mean x - mean y = mean fun i ↦ x i - y i := by
    simp only [mean, Finset.sum_sub_distrib, sub_div]
  have mul {n : Nat} (x : Fin n → ℝ) (c : ℝ) :
      mean (fun i ↦ x i * c) = mean x * c := by
    simp only [mean, ← Finset.sum_mul, div_mul_eq_mul_div]
  rw [sub]
  simp_rw [show ∀ j, (mean fun k ↦ p (a true j k)) - (mean fun k ↦ p (a false j k)) =
      mean fun k ↦ p (a true j k) - p (a false j k) from fun j ↦ sub _ _, eq, mul]
  rw [pow_two]
  simp only [← sub]
  rfl

private theorem move {u v w : Nat} (g : Fin u → Fin v → Fin w → ℝ) :
    (mean fun j ↦ mean fun k ↦ mean fun t ↦ g j k t) =
    mean fun t ↦ mean fun j ↦ mean fun k ↦ g j k t := by
  rw [Phase.Learning.mean_switch (fun t j ↦ mean fun k ↦ g j k t)]
  exact congrArg mean (funext fun j ↦ Phase.Learning.mean_switch (g j))

private theorem signed (p : Inputs S W m q r) (N : Nat → Nat)
    (f : PPT.Reader) (z : Nat) :
    accept p N f true z - accept p N f false z = energy S W N f z := by
  have sub {n : Nat} (x y : Fin n → ℝ) :
      mean x - mean y = mean fun i ↦ x i - y i := by
    simp only [mean, Finset.sum_sub_distrib, sub_div]
  rw [expand, expand, sub, energy]
  refine congrArg mean (funext fun i ↦ ?_)
  rw [move, move (g := fun j k t ↦ mean fun l ↦ mean fun y ↦
    point (trial S W f z i (tape t) (trial S W f z i (tape t) false j k) l y)), sub]
  exact congrArg mean (funext fun t ↦ bool_square (trial S W f z i (tape t)))

abbrev ReplyMap := (Nat × Word) × Word → Word

abbrev ReplyFast (f : ReplyMap) :=
  ComputableInPolyTime f (encProd (encProd encUnary encBits) encBits) encBits

def agrees (p : Inputs S W m q r) (f : ReplyMap) : PPT.Reader := fun ((z,w),a) ↦
  decide (p.program.share (z,right (left w),f ((z,left (left w)),a)) = right w)

theorem agrees_fast (p : Inputs S W m q r) {f : ReplyMap} (hf : ReplyFast f) :
    Fast (agrees p f) := by
  have main := ComputableInPolyTime.fst (encProd encUnary encBits) encBits
  have arg := ComputableInPolyTime.snd (encProd encUnary encBits) encBits
  have head := left_time main.snd'
  have out := hf.comp ((main.fst'.prod (left_time head)).prod arg)
  have test := p.good.time.share.comp (main.fst'.prod ((right_time head).prod out))
  exact test.decide_eq' (right_time main.snd')

private theorem uniform_hit {n : Nat} (v : Fin n → Bool) :
    (mean fun k : Fin (2 ^ n) ↦ point (decide (List.ofFn v = tape k))) =
    1 / (2 ^ n : ℝ) := by
  simp only [tape, point, decide_eq_true_eq, List.ofFn_inj, mean,
    ← Equiv.apply_eq_iff_eq (rank n), Equiv.apply_symm_apply]
  simp

theorem agrees_gap (p : Inputs S W m q r) (f : ReplyMap) (z : Nat)
    (i : Fin (2 ^ (S.pairs z).length)) (a : Word)
    (eq : f ((z,W.pk z (pairAt S z i).1),a) = message S z (pairAt S z i).2) :
    gap S W (agrees p f) z i a = 1 - 1 / 2 ^ bits z := by
  have pos : 0 < 2 ^ (S.pairs z).length := by positivity
  have width : 0 < 2 ^ bits z := by positivity
  rw [gap]
  congr 1
  · simp only [trial, agrees, left_pair, right_pair, eq, p.good.share z, exchange S z i,
      ite_true, decide_eq_true_eq, point, mean_const width, mean_const pos]
  · simp only [trial, agrees, left_pair, right_pair, eq, p.good.share z,
      Bool.false_eq_true, ite_false, uniform_hit, mean_const pos]

noncomputable def matched (S : Setup P bits) (W : Wire P) (N : Nat → Nat)
    (f : ReplyMap) (z : Nat) : ℝ :=
  mean fun i ↦ mean fun t : Fin (2 ^ N z) ↦
    if f ((z,W.pk z (pairAt S z i).1),tape t) = message S z (pairAt S z i).2 then 1 else 0

theorem matched_le (p : Inputs S W m q r) (N : Nat → Nat) (f : ReplyMap) {z : Nat}
    (positive : 0 < bits z) : matched S W N f z ≤ 4 * energy S W N (agrees p f) z := by
  have scale {n : Nat} (g : Fin n → ℝ) :
      4 * mean g = mean fun i ↦ 4 * g i := by
    simp only [mean, ← Finset.mul_sum, mul_div_assoc]
  rw [matched,energy,scale]
  apply Common.Sample.mean_le
  intro i
  rw [scale]
  apply Common.Sample.mean_le
  intro t
  split
  · rename_i eq
    rw [agrees_gap p f z i _ eq]
    have two : (2 : ℝ) ≤ 2 ^ bits z := by
      exact (show (2 : ℝ) = 2 ^ 1 by norm_num).le.trans
        (pow_le_pow_right₀ (by norm_num) positive)
    have half := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) two
    nlinarith [sq_nonneg (1 / (2 : ℝ) - 1 / 2 ^ bits z)]
  · positivity

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK]

theorem conditional_square (p : Inputs S W m q r) (hk : HKR S W)
    (n : ComputableInPolyTime N encUnary encUnary) {f : PPT.Reader} (hf : Fast f) :
    ∃ ε : Nat → ℝ≥0, Cslib.Crypto.Negligible ε ∧
      ∀ z, (ε z : ℝ) = energy S W N f z := by
  refine ⟨_,hk _ (repeat_fast p n hf),?_⟩
  intro z
  have exactDraw (b : Bool) : keyLaw S (Wire.keyInput S W frame) b z =
      ProbComp.eval (drawKey S p.program b z) :=
    ((draw_key_law S p.program b z).trans (sample_key frame p.good.keys p.good.share b z)).symm
  have nonneg : 0 ≤ energy S W N f z := by
    unfold energy mean
    positivity
  simp only [Cslib.Crypto.Game.coe_advantage, Cslib.Crypto.Game.coe_succProbability,
    Cslib.Crypto.Game.coe_succProbability, distinguishingGame_eq_bind,
    exactDraw]
  rw [← signed p N f z] at nonneg ⊢
  simp only [accept, ProbComp.eval_bind] at nonneg ⊢
  exact abs_of_nonneg nonneg

theorem public_reply (p : Inputs S W m q r) (hk : HKR S W)
    (n : ComputableInPolyTime N encUnary encUnary) {f : ReplyMap} (hf : ReplyFast f) :
    ∃ ε : Nat → ℝ≥0, Cslib.Crypto.Negligible ε ∧
      ∀ z, 0 < bits z → matched S W N f z ≤ (ε z : ℝ) := by
  obtain ⟨δ,small,eq⟩ := conditional_square p hk n (agrees_fast p hf)
  refine ⟨_,(small.add small).add (small.add small),?_⟩
  intro z pos
  simp only [Pi.add_apply, NNReal.coe_add, eq]
  exact le_trans (matched_le p N f pos) (le_of_eq (by ring))

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.ConditionalHKR
