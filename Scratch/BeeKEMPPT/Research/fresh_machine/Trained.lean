module

public import Scratch.BeeKEMPPT.Research.fresh_joint.Conditional
public import CslibFrontier.Computability.Probabilistic.Repeat

@[expose] public section

noncomputable section

namespace JointRows.Trained

open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM
open Proofs.BeeKEM.Security.PPT.Frontier.Fields (pair left right left_pair right_pair)
open scoped NNReal

abbrev Train := ℕ × W → ProbComp W
abbrev Valid (t : Train) := IsPPTOn (encProd encUnary encBits) encBits t

variable {X : ℕ → Type} (μ : ∀ z, PMF (X z)) (v : ∀ z, X z → W)
    (s : Sample) (t : Train)

def loaded (z : ℕ) : PMF (X z × W) :=
  (μ z).bind fun x ↦ (ProbComp.eval (t (z,v z x))).map (fun w ↦ (x,w))

def view (z : ℕ) (x : X z × W) := pair (v z x.1) x.2

def after : Sample := fun b y ↦ s b (y.1,left y.2)

def before (d : Reader) : Reader := fun y ↦ do
  let w ← t y.1
  d ((y.1.1, pair y.1.2 w), y.2)

theorem after_ready (hs : Ready s) : Ready (after s) := by
  intro b
  have h := hs b
  realize_ppt [after]

theorem before_fast (ht : Valid t) (d : Reader) (hd : Fast d) : Fast (before t d) := by
  unfold Fast at hd ⊢
  unfold Valid at ht
  realize_ppt [before]

theorem before_rate (d : Reader) (b : Bool) (z : ℕ) :
    rate (loaded μ v t) (view v) (after s) d b z = rate μ v s (before t d) b z := by
  simp only [rate, loaded, view, after, trial, before, PMF.bind_bind, PMF.bind_map,
    ProbComp.eval_bind, left_pair, Function.comp_def]
  congr 1 with x : 1
  exact PMF.bind_comm _ _ _

theorem secure (ht : Valid t) (h : Secure μ v s) :
    Secure (loaded μ v t) (view v) (after s) := by
  intro d hd
  have hm := h _ (before_fast t ht d hd)
  unfold gap
  simp only [before_rate]
  exact hm

def tagged : Train := fun p ↦ do
  let b ← ProbComp.sampleDyadicCoin 1 1
  let x ← if b then s true p else s false p
  return pair (if b then [true] else [false]) x

theorem tagged_time (hs : Ready s) : Valid (tagged s) := by
  have hy := hs true
  have hn := hs false
  unfold Valid
  realize_ppt [tagged]

theorem fair :
    (ProbComp.eval (ProbComp.sampleDyadicCoin 1 1) true).toReal = 1 / 2 := by
  rw [ProbComp.eval_sampleDyadicCoin_true_toReal]
  have h : dyadicSize 1 = 2 := by decide
  rw [h]
  norm_num

def pack (m : ℕ → ℕ) : Train := fun x ↦
  encList encBits <$> OracleComp.replicate (m x.1) (tagged s x)

theorem pack_time (hs : Ready s) {m : ℕ → ℕ}
    (hm : ComputableInPolyTime m encUnary encUnary) : Valid (pack s m) := by
  exact isPPTOn_iff_encoded.mp ((tagged_time s hs).replicate
    (hm.comp (ComputableInPolyTime.fst _ _)))

variable (f : Menu)

def mixture (a : ∀ z, X z → ℕ) (w : ∀ z, X z → ℝ) (z : ℕ) : ℝ :=
  ∑' x, (μ z x).toReal * (w z x * bias s (atRow f (a z x)) (z,v z x))

theorem mixture_sq (a : ∀ z, X z → ℕ) (w : ∀ z, X z → ℝ)
    (hw : ∀ z x, |w z x| ≤ 1) (z : ℕ) :
    (mixture μ v s f a w z) ^ 2 ≤ (selectedScore μ v s f a z : ℝ) := by
  let d := fun x ↦ bias s (atRow f (a z x)) (z,v z x)
  have d1 (x) : |d x| ≤ 1 := abs_bias _ _ _
  have wd (x) : |w z x * d x| ≤ |d x| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hw z x)
  have c := PMF.sq_tsum_toReal_mul_le (μ z) (f := fun x ↦ w z x * d x)
    (fun x _ ↦ (wd x).trans (d1 x))
  refine c.trans (Summable.tsum_le_tsum ?_ ?_ ?_)
  · intro x
    exact mul_le_mul_of_nonneg_left (by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (wd x) 2)
      ENNReal.toReal_nonneg
  · apply PMF.summable_toReal_mul_of_abs_le _ _ (C := 1)
    intro x _
    rw [abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _) ((wd x).trans (d1 x)) 2).trans (by norm_num)
  · apply PMF.summable_toReal_mul_of_abs_le _ _ (C := 1)
    intro x _
    rw [abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _) (d1 x) 2).trans (by norm_num)

theorem mixed_selection (ht : Valid t) (hs : Ready s) (sec : Secure μ v s)
    (k : ℕ → ℕ) (hk : ComputableInPolyTime k encUnary encUnary) (hf : Uniform f) :
    ∃ ε, Negligible ε ∧
      ∀ a : ∀ z, X z × W → ℕ, (∀ z x, a z x ≤ k z) →
      ∀ w : ∀ z, X z × W → ℝ, (∀ z x, |w z x| ≤ 1) →
      ∀ z, |mixture (loaded μ v t) (view v) (after s) f a w z| ≤ (ε z : ℝ) := by
  obtain ⟨ε,he,h⟩ := secure_selection (loaded μ v t) (view v) (after s) k f
    (after_ready s hs) (secure μ v s t ht sec) hk hf
  refine ⟨_,he.sqrt,fun a ha w hw z ↦ ?_⟩
  rw [Real.coe_sqrt]
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  exact (mixture_sq _ _ _ _ a w hw z).trans (NNReal.coe_le_coe.mpr (h a ha z))

end JointRows.Trained

namespace JointRows.Trained

open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM
open Proofs.BeeKEM (Suite)
open Proofs.BeeKEM.Security.PPT Proofs.BeeKEM.Security.PPT.Frontier
open Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Fields (pair left right left_pair right_pair)
open Bee
open scoped NNReal

variable {P : ℕ → Suite} {bits m q r : ℕ → ℕ} {S : Setup P bits} {w : Wire P}
    (p : Inputs S w m q r)

def bare (_ : ℕ) (x : Row) : W := pair x.2.2.1 (pair (pair x.1.1 x.1.2) x.2.1)

def finalTest (d : Reader) (z : ℕ) (x : W) : ProbComp Bool := do
  let a ← gen p z
  let f ← gen p z
  d ((z, pair (right (left x)) (pair (pair a.1 a.2) f.1)), pair (left (left x)) (right x))

theorem final_fast (d : Reader) (hd : Fast d) : IsPPT encBool (finalTest p d) := by
  have hg := p.good.time.pair
  have hp := p.size.pairs
  unfold Fast at hd
  realize_ppt [finalTest, gen]

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

private theorem asPair (x y : W) : frame (x,y) = pair x y := rfl

omit [∀ z, Countable (P z).Coins] [∀ z, MeasurableSingletonClass (P z).Coins] in
theorem final_rate (d : Reader) (b : Bool) (z : ℕ) :
    read (S := S) (w := w) b (finalTest p d) z =
      rate (rows p) bare (labels p) d b z := by
  unfold Bee.read
  rw [← sample_key frame p.good.keys p.good.share]
  simp only [sampleKey, toss_eq, distinguishingGame_eq_bind, PMF.monad_bind_eq_bind,
    PMF.bind_bind, PMF.bind_map, Function.comp_def, asPair, left_pair, right_pair,
    finalTest, rows, rate, bare, gen, labels, trial, ProbComp.eval_bind, ProbComp.eval_pure,
    BitString.eval_sampleList, PMF.pure_bind, PMF.bind_const]
  pmf_swap

omit [∀ z, Countable (P z).Coins] [∀ z, MeasurableSingletonClass (P z).Coins] in
theorem bare_secure (hk : HKR S w) : Secure (rows p) bare (labels p) := by
  intro d hd
  have h : Negligible fun z ↦ Game.advantage
      (read (S := S) (w := w) true (finalTest p d) z)
      (read (S := S) (w := w) false (finalTest p d) z) :=
    hk _ (final_fast p d hd)
  simp_rw [final_rate] at h
  exact h

def projection (showBox : Bool) := if showBox then seen else bare

theorem projected_secure (hk : HKR S w) (se : SingleCPA S w) (showBox : Bool) :
    Secure (rows p) (projection showBox) (labels p) := by
  cases showBox
  · exact bare_secure p hk
  · exact public_secure p hk se

theorem trained_square (hk : HKR S w) (se : SingleCPA S w) (showBox : Bool)
    (t : Train) (ht : Valid t) (k : ℕ → ℕ) (h : ComputableInPolyTime k encUnary encUnary)
    (f : Menu) (hf : Uniform f) :
    ∃ ε, Negligible ε ∧
      ∀ a : ℕ → Row × W → ℕ, (∀ z x, a z x ≤ k z) →
      ∀ z, selectedScore (loaded (rows p) (projection showBox) t) (view (projection showBox))
        (after (labels p)) f a z ≤ ε z :=
  secure_selection _ _ _ k f (after_ready _ (ready p))
    (secure _ _ _ _ ht (projected_secure p hk se showBox)) h hf

theorem train_batch (hk : HKR S w) (se : SingleCPA S w) (showBox : Bool)
    (n k : ℕ → ℕ) (hn : ComputableInPolyTime n encUnary encUnary)
    (h : ComputableInPolyTime k encUnary encUnary) (f : Menu) (hf : Uniform f) :
    ∃ ε, Negligible ε ∧
      ∀ a : ℕ → Row × W → ℕ, (∀ z x, a z x ≤ k z) →
      ∀ z, selectedScore (loaded (rows p) (projection showBox) (pack (labels p) n))
        (view (projection showBox)) (after (labels p)) f a z ≤ ε z :=
  trained_square p hk se showBox _ (pack_time _ (ready p) hn) k h f hf

theorem trained_mixture (hk : HKR S w) (se : SingleCPA S w) (showBox : Bool)
    (t : Train) (ht : Valid t) (k : ℕ → ℕ) (h : ComputableInPolyTime k encUnary encUnary)
    (f : Menu) (hf : Uniform f) :
    ∃ ε, Negligible ε ∧
      ∀ a : ℕ → Row × W → ℕ, (∀ z x, a z x ≤ k z) →
      ∀ c : ℕ → Row × W → ℝ, (∀ z x, |c z x| ≤ 1) →
      ∀ z, |mixture (loaded (rows p) (projection showBox) t) (view (projection showBox))
        (after (labels p)) f a c z| ≤ (ε z : ℝ) :=
  mixed_selection _ _ _ _ _ ht (ready p) (projected_secure p hk se showBox) _ h hf

end JointRows.Trained
