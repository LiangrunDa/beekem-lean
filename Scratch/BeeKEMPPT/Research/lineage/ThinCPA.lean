import Proofs.BeeKEM.PPT.Frontier.Layout
import Proofs.BeeKEM.PPT.Frontier.Accept
import CslibFrontier.Probability.PMF.RealExpect
import CslibFrontier.Tactic.RealizePPT

/-! Restrict the CPA validation domain without computing the new predicate. -/
namespace Proofs.BeeKEM.Security.PPT.Frontier.ThinCPA

open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open scoped NNReal

variable {σ : Type}
abbrev Out (σ : Type) := MessagePair Word × σ
abbrev words (s : σ ↪ Word) := encProd (encMessagePair encBits) s

def ref (enc : Word → ProbComp Word) (A : Stage σ) (x : Out σ) (b : Bool) : ProbComp Bool := do
  let c ← enc (x.1.select b)
  A.guess x.2 c

noncomputable def amplify (enc : Word → ProbComp Word) (A : Stage σ) : Stage (Out σ) where
  choose t := do
    let x ← A.choose t
    return (x.1,x)
  guess x c := calibratedTest (ref enc A x true) (ref enc A x false) (A.guess x.2 c)

variable {enc : Nat → Word → ProbComp Word} {A : Nat → Stage σ} {s : σ ↪ Word}
theorem time (he : IsPPT encBits enc)
    (ha : TwoStage.IsPPT encBits (encMessagePair encBits) encBits encBool s A) :
    TwoStage.IsPPT encBits (encMessagePair encBits) encBits encBool (words s)
      (fun z ↦ amplify (enc z) (A z)) := by
  have first := ha.choose
  have last := ha.guess
  have sampler := he.on
  constructor
  · unfold words
    realize_ppt [amplify]
  · simp only [words, amplify, ref, MessagePair.select_true, MessagePair.select_false]
    realize_ppt

noncomputable def gap (g h : PMF Bool) : ℝ := (g true).toReal - (h true).toReal

private theorem bounded (g h : PMF Bool) : |gap g h| ≤ 1 := by
  simpa only [gap, Crypto.Game.coe_advantage, Crypto.Game.coe_succProbability, NNReal.coe_one]
    using NNReal.coe_le_coe.mpr (Crypto.Game.advantage_le_one g h)

private theorem avg {α : Type} (μ : PMF α) (g h : α → PMF Bool) :
    gap (μ.bind g) (μ.bind h) = ∑' x, (μ x).toReal * gap (g x) (h x) := by
  have hs (k : α → PMF Bool) : Summable fun x ↦ (μ x).toReal * (k x true).toReal :=
    Cslib.Probability.PMF.summable_toReal_mul_of_abs_le μ _ (C := 1) fun x _ ↦ by
      rw [abs_of_nonneg ENNReal.toReal_nonneg]
      exact Cslib.Probability.PMF.toReal_apply_le_one _ _
  simp only [gap, Cslib.Probability.PMF.bind_apply_toReal_tsum, ← (hs g).tsum_sub (hs h), mul_sub]

theorem mixture {α : Type} (μ : PMF α) (f g h j : α → PMF Bool)
    (pt : ∀ x, gap (f x) (g x) ^ 2 ≤ gap (h x) (j x)) :
    Crypto.Game.advantage (μ.bind f) (μ.bind g) ^ 2 ≤
      Crypto.Game.advantage (μ.bind h) (μ.bind j) := by
  apply NNReal.coe_le_coe.mp
  simp only [NNReal.coe_pow, Crypto.Game.coe_advantage, Crypto.Game.coe_succProbability, sq_abs]
  change gap _ _ ^ 2 ≤ |gap _ _|
  apply le_trans _ (le_abs_self _)
  rw [avg, avg]
  refine le_trans (Cslib.Probability.PMF.sq_tsum_toReal_mul_le μ (C := 1)
    (fun x _ ↦ bounded (f x) (g x))) ?_
  refine Summable.tsum_le_tsum (fun x ↦ mul_le_mul_of_nonneg_left (pt x)
    ENNReal.toReal_nonneg) ?_ ?_
  · refine Cslib.Probability.PMF.summable_toReal_mul_of_abs_le μ _ (C := 1) ?_
    intro x _
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (bounded _ _)
  · exact Cslib.Probability.PMF.summable_toReal_mul_of_abs_le μ _ (C := 1)
      (fun _ _ ↦ bounded _ _)

noncomputable def filtered (keep : Out σ → Bool) (enc : Word → ProbComp Word)
    (A : Stage σ) (b : Bool) : PMF Bool :=
  (ProbComp.eval (A.choose [])).bind fun x ↦
    if keep x then ProbComp.eval (ref enc A x b) else PMF.pure false

section Fixed
variable (ok : Word → Bool) (send : Word → PMF Word) (localEnc : Word → ProbComp Word)
    (law : ∀ w, ok w = true → ProbComp.eval (localEnc w) = send w)
    (T : Stage σ)

include law
theorem oriented (b : Bool) :
    play ok send (amplify localEnc T) b = (ProbComp.eval (T.choose [])).bind fun x ↦
      if ok x.1.msg₀ && ok x.1.msg₁ then
        ProbComp.eval (calibratedTest (ref localEnc T x true) (ref localEnc T x false)
          (ref localEnc T x b))
      else PMF.pure false := by
  simp only [play, amplify, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
    PMF.pure_bind]
  apply congrArg (PMF.bind _)
  funext x
  split
  · rename_i good
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp good
    have e := law (x.1.select b) (by cases b; exact u; exact v)
    rw [← e]
    simp only [calibratedTest, ProbComp.eval_bind, ProbComp.eval_map, ref, PMF.map_bind]
    rw [PMF.bind_comm]
  · rfl

theorem filtered_sq (keep : Out σ → Bool)
    (sub : ∀ x, keep x = true → (ok x.1.msg₀ && ok x.1.msg₁) = true) :
    Crypto.Game.advantage (filtered keep localEnc T true) (filtered keep localEnc T false) ^ 2 ≤
      Crypto.Game.advantage (play ok send (amplify localEnc T) true)
        (play ok send (amplify localEnc T) false) := by
  rw [oriented ok send localEnc law T, oriented ok send localEnc law T]
  apply mixture
  intro x
  by_cases legal : (ok x.1.msg₀ && ok x.1.msg₁) = true
  · simp only [legal, ite_true, gap]
    have eq := calibratedTest_gap (ref localEnc T x true) (ref localEnc T x false)
    simp only [Crypto.Game.coe_advantage, Crypto.Game.coe_succProbability, sq_abs] at eq
    split
    · exact eq.symm.le
    · simp only [sub_self, zero_pow (by decide : 2 ≠ 0)]
      exact eq.symm ▸ sq_nonneg _
  · have no : keep x ≠ true := mt (sub x) legal
    simp [no, legal, gap]

theorem filtered_eq (b : Bool) :
    play ok send T b = filtered (fun x ↦ ok x.1.msg₀ && ok x.1.msg₁) localEnc T b := by
  unfold filtered play
  apply congrArg (PMF.bind _)
  funext x
  split
  · rename_i good
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp good
    rw [← law (x.1.select b) (by cases b; exact u; exact v)]
    simp only [ref, ProbComp.eval_bind]
  · rfl

end Fixed

variable {ok ok' : Nat → Word → Bool} {send send' : Nat → Word → PMF Word}
theorem selected (safe : CPA ok send) (he : IsPPT encBits enc)
    (law : ∀ z w, ok z w = true → ProbComp.eval (enc z w) = send z w)
    (ha : TwoStage.IsPPT encBits (encMessagePair encBits) encBits encBool s A)
    (keep : Nat → Out σ → Bool)
    (sub : ∀ z x, keep z x = true → (ok z x.1.msg₀ && ok z x.1.msg₁) = true) :
    Cslib.Crypto.Negligible fun z ↦ Crypto.Game.advantage
      (filtered (keep z) (enc z) (A z) true) (filtered (keep z) (enc z) (A z) false) := by
  have small := safe _ _ _ (time he ha)
  exact Cslib.Crypto.negligible_of_le small.sqrt fun z ↦ NNReal.le_sqrt_iff_sq_le.mpr
    (filtered_sq _ _ _ (law z) _ _ (sub z))

theorem shrink (safe : CPA ok send) (he : IsPPT encBits enc)
    (law : ∀ z w, ok z w = true → ProbComp.eval (enc z w) = send z w)
    (sub : ∀ z w, ok' z w = true → ok z w = true ∧ send' z w = send z w) :
    CPA ok' send' := by
  intro τ state B hb
  let gate (z : Nat) (x : Out τ) := ok' z x.1.msg₀ && ok' z x.1.msg₁
  have le (z : Nat) (x : Out τ) (h : gate z x = true) :
      (ok z x.1.msg₀ && ok z x.1.msg₁) = true := by
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
    exact Bool.and_eq_true_iff.mpr ⟨(sub z _ a).1,(sub z _ b).1⟩
  have law' (z : Nat) (w : Word) (h : ok' z w = true) :
      ProbComp.eval (enc z w) = send' z w :=
    (law z w (sub z w h).1).trans (sub z w h).2.symm
  simp only [filtered_eq _ _ _ (law' _) _ _]
  exact selected safe he law hb gate le

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits} {W : Wire P}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).Coins] [∀ z, MeasurableSingletonClass (P z).DK]
    [∀ z, MeasurableSingletonClass (P z).Coins]

theorem single (p : Inputs S W m q r) (se : SingleCPA S W)
    (sub : ∀ z w, ok' z w = true → valid S z w = true ∧ send' z w = PPT.encrypt S W.ciphertext z w) :
    CPA ok' send' :=
  shrink se (draw_cipher_time p.size.secret p.size.coins p.good.time)
    (fun z w h ↦ (draw_cipher_law S p.program z w).trans (sample_cipher p.good.encrypt z w h)) sub

#print axioms selected
#print axioms shrink
#print axioms single

end Proofs.BeeKEM.Security.PPT.Frontier.ThinCPA
