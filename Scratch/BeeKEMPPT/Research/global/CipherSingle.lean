import Scratch.BeeKEMPPT.Research.fresh_probability.TrialPairSupport
import Scratch.BeeKEMPPT.Research.matrix.PublicTape

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialTrace.Paired.Cipher

open IdealSecret Live Live.Wide Live.Wide.Select PPT PPT.Frontier PPT.Frontier.Fields
open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM ComputableInPolyTime Finset
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Record.Machine (tapeLength)
open scoped BigOperators NNReal ENNReal

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 720000

variable {P : ℕ → Suite} {bits m q r : ℕ → ℕ} {S : Setup P bits} {W : Wire P}

structure Single where
  width : ℕ → ℕ
  ask : (ℕ × ℕ) × Word → Word × Word
  answer : (ℕ × ℕ) × Word × Word → Bool

namespace Single
variable (u : Single)

def test (z n : ℕ) : Stage Word where
  choose _ := (fun t ↦ requestState (u.ask ((z,n),t),t)) <$> BitString.sampleList (u.width z)
  guess t c := pure (u.answer ((z,n),t,c))

structure Fast : Prop where
  width : ComputableInPolyTime u.width encUnary encUnary
  ask : ComputableInPolyTime u.ask (encProd (encProd encUnary encUnary) encBits)
    (encProd encBits encBits)
  answer : ComputableInPolyTime u.answer
    (encProd (encProd encUnary encUnary) (encProd encBits encBits)) encBool

def Honest (S : Setup P bits) : Prop :=
  ∀ z n, ∀ t : Bits (u.width z),
    let a := u.ask ((z,n),List.ofFn t)
    PPT.valid S z a.1 = true ∧ PPT.valid S z a.2 = true

variable {u}

theorem fast (h : u.Fast) : StageTime encBits u.test := by
  refine ⟨?_,h.answer.isPPTOn⟩
  exact PPT.Frontier.prepare_time (f := fun x ↦ (u.ask x,x.2))
    (h.width.comp (by fun_prop)) (h.ask.prod (by fun_prop))

theorem legal (h : u.Honest S) (z n : ℕ) : Legal (PPT.valid S z) (u.test z n) := by
  intro x hx
  simp only [test,ProbComp.eval_map,BitString.eval_sampleList,BitString.uniformList,
    PMF.support_map] at hx
  obtain ⟨_,⟨t,_,rfl⟩,rfl⟩ := hx
  exact (Bool.and_eq_true _ _).mpr (h z n t)

theorem uniform_bind {α : Type} [Fintype α] [Nonempty α] (f : α → PMF Bool) :
    (((Cslib.Probability.PMF.uniformOfFintype α).bind f) true).toReal =
      𝔼 a, (f a true).toReal := by
  rw [PMF.bind_apply,tsum_fintype,ENNReal.toReal_sum
    (fun a _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)),
    Fintype.expect_eq_sum_div_card,div_eq_inv_mul,Finset.mul_sum]
  simp only [Cslib.Probability.PMF.uniformOfFintype_apply,ENNReal.toReal_mul,ENNReal.toReal_inv,
    ENNReal.toReal_natCast]

theorem pure_value (b : Bool) : ((PMF.pure b) true).toReal = Indexed.value b := by
  cases b <;> simp [PMF.pure_apply, Indexed.value]

variable (u)

def score (C : Local) (z n : ℕ) (t k w : Word) (b : Bool) : ℝ :=
  let a := u.ask ((z,n),t)
  Indexed.value (u.answer ((z,n),t,C.encrypt (((z,if b then a.2 else a.1),k),w)))

def gap (S : Setup P bits) (C : Local) (z n : ℕ) : ℝ :=
  𝔼 t : Bits (u.width z), 𝔼 k : Bits (bits z), 𝔼 w : Bits (S.coins z).length,
    (u.score C z n (List.ofFn t) (List.ofFn k) (List.ofFn w) true -
      u.score C z n (List.ofFn t) (List.ofFn k) (List.ofFn w) false)

theorem reference_value (S : Setup P bits) (C : Local) (z n : ℕ) (b : Bool) :
    (((reference (drawCipher S C) u.test b z n).eval) true).toReal =
      𝔼 t : Bits (u.width z), 𝔼 k : Bits (bits z), 𝔼 w : Bits (S.coins z).length,
        u.score C z n (List.ofFn t) (List.ofFn k) (List.ofFn w) b := by
  cases b <;> simp only [reference,test,drawCipher,ProbComp.eval_bind,ProbComp.eval_map,
    BitString.eval_sampleList,BitString.uniformList,ProbComp.eval_pure,PMF.bind_map,PMF.bind_bind,
    PMF.pure_bind,Function.comp_def,uniform_bind,pure_value,requestState,MessagePair.select,
    score,Bool.cond_true,Bool.cond_false,Bool.false_eq_true,ite_true,ite_false]

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).Coins] [∀ z, MeasurableSingletonClass (P z).DK]
    [∀ z, MeasurableSingletonClass (P z).Coins]

theorem small (p : Inputs S W m q r) (se : SingleCPA S W) (ht : u.Fast) (ho : u.Honest S)
    {bound : ℕ → ℕ} (hb : ComputableInPolyTime bound encUnary encUnary) :
    ∃ ε : ℕ → ℝ≥0, Cslib.Crypto.Negligible ε ∧ ∀ z n, 1 ≤ n → n ≤ bound z+2 →
      |u.gap S p.program z n| ≤ ε z := by
  have law := fun z w hw ↦ (draw_cipher_law S p.program z w).trans
    (sample_cipher p.good.encrypt z w hw)
  obtain ⟨ε,hε,small⟩ := cpa_uniform se (bounded hb)
    (draw_cipher_time p.size.secret p.size.coins p.good.time) law (fast ht) (legal ho)
  refine ⟨fun z ↦ (ε z).toNNReal,?_,?_⟩
  · exact (PPT.negligible_iff _).mpr hε
  intro z n hl hu
  have hs := small z n hl hu
  dsimp only at hs
  rw [← reference_law (legal ho) law,← reference_law (legal ho) law,
    reference_value,reference_value] at hs
  simp only [gap,expect_sub_distrib]
  exact hs.trans (Real.le_coe_toNNReal _)

end Single

#print axioms Single.small
end Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialTrace.Paired.Cipher
