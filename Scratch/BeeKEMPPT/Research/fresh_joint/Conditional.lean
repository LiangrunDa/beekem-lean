module

public import CslibFrontier.Crypto.Computational.UniformChoice
public import CslibFrontier.Probability.PMF.RealExpect
public import CslibFrontier.Probability.PMF.UniformEval
public import CslibFrontier.Crypto.Negligible.Basic
public import CslibFrontier.Crypto.Game.Hybrid
public import CslibFrontier.Computability.Probabilistic.UniformNat
public import CslibFrontier.Tactic.RealizePPT
public import Proofs.BeeKEM.PPT.Frontier.Fields
public import CslibFrontier.Tactic.PMFSwap
public import CslibFrontier.Probability.PMF.Bind

@[expose] public section

noncomputable section

namespace JointRows

open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM
open scoped NNReal

abbrev W := List Bool
abbrev Sample := Bool → ℕ × W → ProbComp W
abbrev Reader := (ℕ × W) × W → ProbComp Bool
abbrev Menu := ((ℕ × W) × ℕ) × W → ProbComp Bool
abbrev Fast (d : Reader) := IsPPTOn (encProd (encProd encUnary encBits) encBits) encBool d
abbrev Ready (s : Sample) := ∀ b, IsPPTOn (encProd encUnary encBits) encBits (s b)
abbrev Uniform (d : Menu) := IsPPTOn
  (encProd (encProd (encProd encUnary encBits) encUnary) encBits) encBool d

variable {X : ℕ → Type} (μ : ∀ z, PMF (X z)) (v : ∀ z, X z → W)
    (s : Sample) (d : Reader)

def trial (b : Bool) (p : ℕ × W) : ProbComp Bool := s b p >>= fun y ↦ d (p,y)

def rate (b : Bool) (z : ℕ) : PMF Bool :=
  (μ z).bind fun x ↦ ProbComp.eval (trial s d b (z,v z x))

def gap (z : ℕ) := Game.advantage (rate μ v s d true z) (rate μ v s d false z)

def Secure := ∀ t : Reader, Fast t → Negligible (gap μ v s t)

def bias (p : ℕ × W) : ℝ :=
  (ProbComp.eval (trial s d true p) true).toReal -
    (ProbComp.eval (trial s d false p) true).toReal

def score (z : ℕ) : ℝ≥0 := ⟨∑' x, (μ z x).toReal * bias s d (z,v z x) ^ 2,
  tsum_nonneg fun _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)⟩

def calibrated : Reader := fun p ↦
  calibratedTest (trial s d true p.1) (trial s d false p.1) (d p)

theorem calibrated_fast (hs : Ready s) (hd : Fast d) : Fast (calibrated s d) := by
  have yes := hs true
  have no := hs false
  unfold Fast at hd ⊢
  realize_ppt [calibrated, trial]

theorem trial_calibrated (p : ℕ × W) (b : Bool) :
    ProbComp.eval (trial s (calibrated s d) b p) =
      ProbComp.eval (calibratedTest (trial s d true p) (trial s d false p) (trial s d b p)) := by
  simp only [trial, calibrated, calibratedTest, ProbComp.eval_bind, ProbComp.eval_map, map_bind]
  exact PMF.bind_comm _ _ _

theorem bias_eq (p : ℕ × W) : bias s (calibrated s d) p = bias s d p ^ 2 := by
  unfold bias
  rw [trial_calibrated, trial_calibrated]
  simpa only [Game.coe_advantage, Game.coe_succProbability, sq_abs] using
    calibratedTest_gap (trial s d true p) (trial s d false p)

theorem signed (z : ℕ) :
    (rate μ v s d true z true).toReal - (rate μ v s d false z true).toReal =
      ∑' x, (μ z x).toReal * bias s d (z,v z x) := by
  have sm (b : Bool) : Summable fun x ↦
      (μ z x).toReal * (ProbComp.eval (trial s d b (z,v z x)) true).toReal := by
    apply PMF.summable_toReal_mul_of_abs_le _ _ (C := 1)
    intro x _
    rw [abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simp [PMF.coe_le_one])
  rw [rate, rate, PMF.bind_apply_toReal_tsum, PMF.bind_apply_toReal_tsum, ← (sm true).tsum_sub
    (sm false)]
  exact tsum_congr fun x ↦ (mul_sub _ _ _).symm

theorem score_eq (z : ℕ) : score μ v s d z = gap μ v s (calibrated s d) z := by
  apply NNReal.eq
  rw [gap, Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability, signed]
  simp only [bias_eq]
  exact (abs_of_nonneg (score μ v s d z).val_nonneg).symm

theorem abs_bias (p : ℕ × W) : |bias s d p| ≤ 1 := by
  have le := NNReal.coe_le_coe.mpr (Game.advantage_le_one
    (ProbComp.eval (trial s d true p)) (ProbComp.eval (trial s d false p)))
  simpa only [bias, Game.coe_advantage, Game.coe_succProbability, NNReal.coe_one] using le

theorem gap_sq (z : ℕ) : gap μ v s d z ^ 2 ≤ score μ v s d z := by
  apply NNReal.coe_le_coe.mp
  rw [NNReal.coe_pow, gap, Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability,
    signed, sq_abs]
  exact PMF.sq_tsum_toReal_mul_le (μ z) fun x _ ↦ abs_bias s d (z,v z x)

theorem secure_iff (hs : Ready s) :
    Secure μ v s ↔ ∀ t : Reader, Fast t → Negligible (score μ v s t) := by
  constructor
  · intro h t ht
    rw [funext (score_eq μ v s t)]
    exact h _ (calibrated_fast s t hs ht)
  · intro h t ht
    exact negligible_of_le (h t ht).sqrt fun z ↦
      NNReal.le_sqrt_iff_sq_le.mpr (gap_sq μ v s t z)

variable (k : ℕ → ℕ) (f : Menu)

def atRow (i : ℕ) : Reader := fun p ↦ f ((p.1,i),p.2)

def randomRow : Reader := fun p ↦
  UniformChoice.test (k p.1.1) (s true p.1) (s false p.1)
    (fun i y ↦ f ((p.1,i),y)) p.2

theorem randomRow_fast (hs : Ready s) (hk : ComputableInPolyTime k encUnary encUnary)
    (hf : Uniform f) : Fast (randomRow s k f) := by
  have yes := hs true
  have no := hs false
  unfold Fast randomRow
  unfold Uniform at hf
  realize_ppt

theorem randomRow_exact (p : ℕ × W) :
    bias s (randomRow s k f) p =
      (∑ i : Fin (dyadicSize (k p.1)), bias s (atRow f i.val) p ^ 2) /
        dyadicSize (k p.1) := by
  have hgap := fun i : Fin (dyadicSize (k p.1)) ↦
    calibratedTest_gap (trial s (atRow f i.val) true p) (trial s (atRow f i.val) false p)
  simp only [trial, atRow, Game.coe_advantage, Game.coe_succProbability, sq_abs] at hgap
  unfold bias trial randomRow
  simp only [UniformChoice.eval_bind_test, PMF.monad_bind_eq_bind,
    PMF.uniformOfFintype_bind_apply_toReal, Fintype.card_fin, ← sub_div,
    ← Finset.sum_sub_distrib, hgap, atRow]

private theorem term_le {n : ℕ} (hn : 0 < n) (g : ℕ → ℝ) {i : ℕ} (hi : i < n) :
    g i ^ 2 ≤ n * ((∑ j : Fin n, g j.val ^ 2) / n) := by
  rw [mul_div_cancel₀ _ (Nat.cast_pos.mpr hn : (0 : ℝ) < n).ne']
  exact Finset.single_le_sum (f := fun j : Fin n ↦ g j.val ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (⟨i,hi⟩ : Fin n))

theorem randomRow_le (p : ℕ × W) (i : ℕ) (hi : i ≤ k p.1) :
    bias s (atRow f i) p ^ 2 ≤ dyadicSize (k p.1) * bias s (randomRow s k f) p := by
  rw [randomRow_exact]
  exact term_le (dyadicSize_pos _) (fun j ↦ bias s (atRow f j) p) (hi.trans_lt (lt_dyadicSize _))

def selectedScore (a : ∀ z, X z → ℕ) (z : ℕ) : ℝ≥0 :=
  ⟨∑' x, (μ z x).toReal * bias s (atRow f (a z x)) (z, v z x) ^ 2,
    tsum_nonneg fun _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)⟩

theorem select_bound (a : ∀ z, X z → ℕ) (ha : ∀ z x, a z x ≤ k z) (z : ℕ) :
    selectedScore μ v s f a z ≤ dyadicSize (k z) * gap μ v s (randomRow s k f) z := by
  apply NNReal.coe_le_coe.mp
  rw [NNReal.coe_mul, NNReal.coe_natCast, gap, Game.coe_advantage, Game.coe_succProbability,
    Game.coe_succProbability, signed]
  have h := PMF.summable_toReal_mul_of_abs_le (μ z) _ (C := 1)
    (fun x _ ↦ abs_bias s (randomRow s k f) (z,v z x))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _))
  rw [← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun x ↦ ?_) ?_ (h.mul_left _)
  · rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (randomRow_le s k f (z,v z x) (a z x) (ha z x))
      ENNReal.toReal_nonneg
  · apply PMF.summable_toReal_mul_of_abs_le _ _ (C := 1)
    intro x _
    rw [abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _) (abs_bias _ _ _) 2).trans (by norm_num)

theorem secure_selection (hs : Ready s) (sec : Secure μ v s)
    (hk : ComputableInPolyTime k encUnary encUnary) (hf : Uniform f) :
    ∃ ε, Negligible ε ∧ ∀ a : ∀ z, X z → ℕ, (∀ z x, a z x ≤ k z) →
      ∀ z, selectedScore μ v s f a z ≤ ε z := by
  have neg := (sec _ (randomRow_fast s k f hs hk hf)).polynomiallyBounded_mul
    (dyadicSize_polynomiallyBounded.comp hk.polynomiallyBounded)
  exact ⟨_,neg,select_bound μ v s k f⟩

end JointRows

namespace JointRows.Bee

open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM
open Proofs.BeeKEM (Suite)
open Proofs.BeeKEM.Security.PPT Proofs.BeeKEM.Security.PPT.Frontier
open Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Fields (pair left right left_pair right_pair)
open scoped NNReal

variable {P : ℕ → Suite} {bits m q r : ℕ → ℕ} {S : Setup P bits} {w : Wire P}
    (p : Inputs S w m q r)

def gen (z : ℕ) : ProbComp (W × W) := do
  let t ← BitString.sampleList (S.pairs z).length
  return p.program.pair (z,t)

def labels : Sample := fun b v ↦ do
  let y ← gen p v.1
  let u ← BitString.sampleList (bits v.1)
  return pair y.1 (if b then p.program.share (v.1, left v.2, y.2) else u)

theorem ready : Ready (labels p) := by
  have hg := p.good.time.pair
  have hq := p.good.time.share
  have hp := p.size.pairs
  have hn := p.size.secret
  intro b
  cases b <;> realize_ppt [labels,gen]

abbrev Row := (W × W) × W × W × W

def rows (z : ℕ) : PMF Row :=
  ProbComp.eval do
    let a ← gen p z
    let f ← gen p z
    let m ← gen p z
    let u ← BitString.sampleList (S.coins z).length
    let k := p.program.share (z, f.1, a.2)
    return (a,f.1,m.1,p.program.encrypt (((z,m.2),k),u))

def seen (_ : ℕ) (x : Row) := pair x.2.2.1 (pair (pair x.1.1 x.2.1) x.2.2.2)
def full (_ : ℕ) (x : Row) := pair x.2.2.1 (pair (pair (pair x.1.1 x.1.2) x.2.1) x.2.2.2)

theorem scalar_iff : Secure (rows p) full (labels p) ↔
    ∀ d, Fast d → Negligible (score (rows p) full (labels p) d) :=
  secure_iff _ _ _ (ready p)

variable (d : Reader) (b : Bool)

def first (z : ℕ) (x : W) : ProbComp Bool := do
  let m ← gen p z
  let u ← BitString.sampleList (S.coins z).length
  let c := p.program.encrypt (((z,m.2),right x),u)
  trial (labels p) d b (z,pair m.1 (pair (left x) c))

def stage (z : ℕ) : Stage W where
  choose _ := do
    let a ← gen p z
    let f ← gen p z
    let m ← gen p z
    let pad ← gen p z
    return (⟨pad.2,m.2⟩, pair m.1 (pair a.1 f.1))
  guess x c := trial (labels p) d b (z,pair (left x) (pair (right x) c))

def last (z : ℕ) (x : W) : ProbComp Bool := do
  let a ← gen p z
  let f ← gen p z
  let pad ← gen p z
  let c ← drawCipher S p.program z pad.2
  d ((z,pair (right (left x)) (pair (pair a.1 f.1) c)), pair (left (left x)) (right x))

variable (hd : Fast d)
include hd

theorem first_fast : IsPPT encBool (first p d b) := by
  have hg := p.good.time.pair
  have he := p.good.time.encrypt
  have hp := p.size.pairs
  have hc := p.size.coins
  have hl := ready p b
  unfold Fast at hd
  realize_ppt [first,gen,trial]

theorem stage_fast :
    TwoStage.IsPPT encBits (encMessagePair encBits) encBits encBool encBits (stage p d b) := by
  have hg := p.good.time.pair
  have hp := p.size.pairs
  have hl := ready p b
  unfold Fast at hd
  constructor
  · realize_ppt [stage,gen]
  · realize_ppt [stage,trial]

theorem last_fast : IsPPT encBool (last p d) := by
  have hg := p.good.time.pair
  have hp := p.size.pairs
  have he := draw_cipher_time p.size.secret p.size.coins p.good.time
  unfold Fast at hd
  realize_ppt [last,gen]

omit hd

theorem valid_stage (z : ℕ) : Legal (valid S z) (stage p d b z) := by
  intro x hx
  simp only [stage, gen, ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList,
    ← toss_eq, toss, PMF.bind_map, PMF.bind_bind, PMF.pure_bind, Function.comp_apply,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hx
  obtain ⟨_,_,_,_,t,_,u,_,rfl⟩ := hx
  simp only [p.good.keys z, valid_message, Bool.and_self]

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

def cipher (t : Bool) (z : ℕ) :=
  play (valid S z) (encrypt S w.ciphertext z) (stage p d b z) t

omit [∀ z, Countable (P z).PK] [∀ z, MeasurableSingletonClass (P z).PK]
  [∀ z, MeasurableSingletonClass (P z).SK] in
theorem cipher_eq (t : Bool) (z : ℕ) :
    cipher p d b t z = (ProbComp.eval ((stage p d b z).choose [])).bind fun x ↦
      (ProbComp.eval (drawCipher S p.program z (x.1.select t))).bind fun c ↦
        ProbComp.eval ((stage p d b z).guess x.2 c) := by
  unfold cipher play
  refine PMF.bind_congr_on_support _ _ _ fun x hx ↦ ?_
  have ok := valid_stage p d b z x hx
  have hm : valid S z (x.1.select t) = true := by
    cases t
    · exact (Bool.and_eq_true_iff.mp ok).1
    · exact (Bool.and_eq_true_iff.mp ok).2
  rw [ite_eq_left ok, draw_cipher_law, sample_cipher p.good.encrypt z _ hm]

def read (t : Bool) (h : Distinguisher) (z : ℕ) :=
  distinguishingGame (keyLaw S (Wire.keyInput S w frame) t z) (h z)

private theorem asPair (x y : W) : frame (x,y) = pair x y := rfl

omit [∀ z, Countable (P z).Coins] [∀ z, MeasurableSingletonClass (P z).Coins] in
theorem first_eq (z : ℕ) :
    read (S := S) (w := w) true (first p d b) z = rate (rows p) seen (labels p) d b z := by
  unfold read
  rw [← sample_key frame p.good.keys p.good.share]
  simp only [sampleKey, toss_eq, distinguishingGame_eq_bind, PMF.monad_bind_eq_bind,
    PMF.bind_bind, PMF.bind_map, Function.comp_def, ite_true, asPair, left_pair,
    right_pair, first, rows, rate, seen, gen, ProbComp.eval_bind, ProbComp.eval_pure,
    BitString.eval_sampleList, PMF.pure_bind, PMF.bind_const]

theorem first_cipher (z : ℕ) :
    read (S := S) (w := w) false (first p d b) z = cipher p d b true z := by
  unfold read
  rw [← sample_key frame p.good.keys p.good.share, cipher_eq]
  simp only [sampleKey, toss_eq, distinguishingGame_eq_bind, PMF.monad_bind_eq_bind,
    PMF.bind_bind, PMF.bind_map, Function.comp_def, Bool.false_eq_true, ite_false,
    asPair, left_pair, right_pair, first, stage, gen, drawCipher,
    MessagePair.select_true, ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList,
    PMF.pure_bind, PMF.bind_const]
  pmf_swap

theorem last_cipher (z : ℕ) :
    read (S := S) (w := w) b (last p d) z = cipher p d b false z := by
  unfold read
  rw [← sample_key frame p.good.keys p.good.share, cipher_eq]
  simp only [sampleKey, toss_eq, distinguishingGame_eq_bind, PMF.monad_bind_eq_bind,
    PMF.bind_bind, PMF.bind_map, Function.comp_def, asPair, left_pair, right_pair,
    last, stage, labels, trial, gen, drawCipher, MessagePair.select_false, ProbComp.eval_bind,
    ProbComp.eval_pure, BitString.eval_sampleList, PMF.pure_bind]
  pmf_hoist (occ := 10) (BitString.uniformList (S.pairs z).length)
  congr 1 with y : 1
  pmf_hoist (occ := 7) (BitString.uniformList (S.pairs z).length)
  congr 1 with m : 1
  pmf_swap

theorem public_secure (hk : HKR S w) (se : SingleCPA S w) : Secure (rows p) seen (labels p) := by
  intro t ht
  have side (b : Bool) : Negligible fun z ↦ Game.advantage
      (rate (rows p) seen (labels p) t b z) (cipher p t b false z) := by
    have one : Negligible fun z ↦ Game.advantage
        (read (S := S) (w := w) true (first p t b) z)
        (read (S := S) (w := w) false (first p t b) z) :=
      hk _ (first_fast p t b ht)
    have two : Negligible fun z ↦ Game.advantage (cipher p t b true z) (cipher p t b false z) :=
      se W encBits _ (stage_fast p t b ht)
    simp_rw [first_eq, first_cipher] at one
    exact negligible_of_le (one.add two) fun _ ↦ Game.advantage_triangle _ _ _
  have middle : Negligible fun z ↦ Game.advantage
      (read (S := S) (w := w) true (last p t) z) (read (S := S) (w := w) false (last p t) z) :=
    hk _ (last_fast p t ht)
  simp_rw [last_cipher] at middle
  refine negligible_of_le ((side true).add (middle.add (side false))) fun z ↦ ?_
  unfold gap
  apply le_trans (Game.advantage_triangle _ (cipher p t true false z) _)
  apply add_le_add le_rfl
  apply le_trans (Game.advantage_triangle _ (cipher p t false false z) _)
  exact add_le_add le_rfl (Game.advantage_comm _ _).le

theorem public_conditional (hk : HKR S w) (se : SingleCPA S w)
    (k : ℕ → ℕ) (h : ComputableInPolyTime k encUnary encUnary) (f : Menu) (hf : Uniform f) :
    ∃ ε, Negligible ε ∧ ∀ a : ℕ → Row → ℕ, (∀ z x, a z x ≤ k z) →
      ∀ z, selectedScore (rows p) seen (labels p) f a z ≤ ε z :=
  secure_selection _ _ _ k f (ready p) (public_secure p hk se) h hf

end JointRows.Bee

#print axioms JointRows.Bee.public_conditional
#print axioms JointRows.Bee.scalar_iff
