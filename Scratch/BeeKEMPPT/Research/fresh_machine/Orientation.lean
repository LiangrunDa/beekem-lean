module

public import Scratch.BeeKEMPPT.Research.fresh_machine.Residual
public import CslibFrontier.Probability.PMF.Bool

@[expose] public section

noncomputable section

namespace JointRows.Trained

open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM
open Proofs.BeeKEM.Security.PPT.Frontier.Fields (pair left right left_pair right_pair)
open scoped NNReal

def same (q : ProbComp Bool) (r : Bool → ProbComp Bool) : ProbComp Bool := do
  let b ← q
  let y ← r b
  return y == b

def mean (q : ProbComp Bool) := 2 * (ProbComp.eval q true).toReal - 1

theorem same_rate (q : ProbComp Bool) (r : Bool → ProbComp Bool) :
    (ProbComp.eval (same q r) true).toReal =
      (ProbComp.eval q true).toReal * (ProbComp.eval (r true) true).toReal +
      (ProbComp.eval q false).toReal * (ProbComp.eval (r false) false).toReal := by
  simp only [same, ProbComp.eval_bind, PMF.bind_apply_toReal_tsum, tsum_bool, ProbComp.eval_pure]
  simp [PMF.pure_apply]
  ring

theorem same_mean (p q : ProbComp Bool) :
    mean (same p (fun _ ↦ q)) = mean p * mean q := by
  unfold mean
  rw [same_rate]
  simp only [PMF.toReal_false_eq_one_sub]
  ring

variable (s : Sample) (d : Reader)

def mark (p : ℕ × W) : ProbComp Bool := do
  let v ← tagged s p
  let y ← d (p,right v)
  return decide (left v = (if y then [true] else [false]))

theorem mark_fast (hs : Ready s) (hd : Fast d) :
    IsPPTOn (encProd encUnary encBits) encBool (mark s d) := by
  have ht := tagged_time s hs
  unfold Valid at ht
  unfold Fast at hd
  realize_ppt [mark]

theorem mark_eval (p : ℕ × W) :
    ProbComp.eval (mark s d p) =
      ProbComp.eval (same (ProbComp.sampleDyadicCoin 1 1) (fun b ↦ trial s d b p)) := by
  simp only [mark, tagged, same, trial, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.bind_bind]
  congr 1 with b : 1
  cases b <;> simp only [ite_true, Bool.false_eq_true, ite_false, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, left_pair, right_pair] <;>
    congr 1 with x : 1 <;> congr 1 with y : 1 <;> cases y <;> rfl

theorem mark_mean (p : ℕ × W) : mean (mark s d p) = bias s d p := by
  unfold mean bias
  rw [mark_eval, same_rate]
  simp only [PMF.toReal_false_eq_one_sub, fair]
  ring

def twice (p : ℕ × W) : ProbComp Bool := same (mark s d p) (fun _ ↦ mark s d p)

theorem twice_mean (p : ℕ × W) :
    mean (twice s d p) = bias s d p ^ 2 := by
  rw [twice, same_mean, mark_mean, sq]

theorem twice_fast (hs : Ready s) (hd : Fast d) :
    IsPPTOn (encProd encUnary encBits) encBool (twice s d) := by
  have h := mark_fast s d hs hd
  realize_ppt [twice, same]

def points : List Bool → ℝ
  | [] => 0
  | b :: t => (if b then 1 else -1) + points t

def shots (q : ProbComp Bool) (n : ℕ) : PMF W :=
  ProbComp.eval (OracleComp.replicate n q)

theorem shots_finite (q : ProbComp Bool) (n : ℕ) : (shots q n).support.Finite := by
  rw [shots, ProbComp.eval_replicate_iid, PMF.support_map]
  exact (Set.toFinite _).image _

theorem shot_step (q : ProbComp Bool) (n : ℕ) (f : W → ℝ) :
    (∑' u, (shots q (n+1) u).toReal * f u) =
      (ProbComp.eval q true).toReal * (∑' u, (shots q n u).toReal * f (true :: u)) +
      (ProbComp.eval q false).toReal * (∑' u, (shots q n u).toReal * f (false :: u)) := by
  have ss (b : Bool) : ((shots q n).map (List.cons b)).support.Finite := by
    rw [PMF.support_map]
    exact (shots_finite _ _).image _
  have en : shots q (n+1) =
      (ProbComp.eval q).bind (fun b ↦ (shots q n).map (List.cons b)) := by
    simp only [shots, OracleComp.replicate_succ, ProbComp.eval_bind, ProbComp.eval_map]
  rw [en, PMF.tsum_bind_toReal_mul _ (Set.toFinite _) _ (fun b _ ↦ ss b), tsum_bool]
  simp only [PMF.tsum_map_toReal_mul _ (shots_finite _ _)]
  ring

theorem shot_square (q : ProbComp Bool) (n : ℕ) (a : ℝ) :
    (∑' u, (shots q n u).toReal * (a + points u)^2) =
      (a + n * mean q)^2 + n * (1 - (mean q)^2) := by
  induction n generalizing a with
  | zero =>
    rw [tsum_eq_single []]
    · simp [shots,points]
    · intro u hu
      simp [shots,PMF.pure_apply,hu]
  | succ n ih =>
    have h := shot_step q n (fun u ↦ (a + points u)^2)
    simp only [points, Bool.false_eq_true, ite_true, ite_false, ← add_assoc,
      ih, PMF.toReal_false_eq_one_sub] at h
    refine h.trans ?_
    unfold mean
    push_cast
    ring

def empirical (q : ProbComp Bool) (n : ℕ) :=
  ∑' u, (shots q n u).toReal * (points u / n)^2

theorem empirical_eq (q : ProbComp Bool) {n : ℕ} (hn : 0 < n) :
    empirical q n = 1/(n:ℝ) + (1 - 1/(n:ℝ)) * (mean q)^2 := by
  have he : empirical q n = (∑' u, (shots q n u).toReal * (0 + points u)^2) / (n:ℝ)^2 := by
    unfold empirical
    rw [← tsum_div_const]
    simp only [zero_add, div_pow, mul_div_assoc]
  rw [he, shot_square]
  have h : 0 < (n:ℝ) := by exact_mod_cast hn
  field_simp
  ring

theorem empirical_error (p : ℕ × W) {n : ℕ} (hn : 0 < n) :
    empirical (mark s d p) n = 1/(n:ℝ) +
      (1 - 1/(n:ℝ)) * (bias s d p)^2 := by
  rw [empirical_eq _ hn, mark_mean]

variable {X : ℕ → Type} (μ : ∀ z, PMF (X z)) (v : ∀ z, X z → W) (f : Menu)
    (a : ∀ z, X z → ℕ)

def validation (z n : ℕ) : ℝ :=
  ∑' x, (μ z x).toReal * empirical (mark s (atRow f (a z x)) (z,v z x)) n

theorem validation_eq (z : ℕ) {n : ℕ} (hn : 0 < n) :
    validation s μ v f a z n = 1/(n:ℝ) +
      (1 - 1/(n:ℝ)) * selectedScore μ v s f a z := by
  unfold validation
  simp only [empirical_error _ _ _ hn]
  exact PMF.tsum_toReal_mul_affine _ _ _ (sum_square (μ z)
    (fun x ↦ bias s (atRow f (a z x)) (z,v z x)) (fun _ ↦ abs_bias _ _ _))

theorem validation_le (z : ℕ) {n : ℕ} (hn : 0 < n) :
    validation s μ v f a z n ≤ 1/(n:ℝ) + selectedScore μ v s f a z := by
  rw [validation_eq _ _ _ _ _ z hn]
  exact add_le_add_right (mul_le_of_le_one_left (NNReal.coe_nonneg _)
    (sub_le_self _ (by positivity))) _

open Proofs.BeeKEM (Suite)
open Proofs.BeeKEM.Security.PPT Proofs.BeeKEM.Security.PPT.Frontier
open Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Bee

variable {P : ℕ → Suite} {bits m q r : ℕ → ℕ} {S : Setup P bits} {w : Wire P}
    (p : Inputs S w m q r)

def complete (z n : ℕ) : ℝ :=
  ∑' x, (rows p z x).toReal * empirical (mark (labels p) d (z,full z x)) n

theorem complete_eq (z : ℕ) {n : ℕ} (hn : 0 < n) :
    complete d p z n = 1/(n:ℝ) +
      (1 - 1/(n:ℝ)) * score (rows p) full (labels p) d z := by
  unfold complete
  simp only [empirical_error _ _ _ hn]
  exact PMF.tsum_toReal_mul_affine _ _ _ (sum_square (rows p z)
    (fun x ↦ bias (labels p) d (z,full z x)) (fun _ ↦ abs_bias _ _ _))

theorem completion_two (z : ℕ) :
    (score (rows p) full (labels p) d z : ℝ) = 2 * complete d p z 2 - 1 := by
  rw [complete_eq _ _ z (by decide : 0 < 2)]
  push_cast
  ring

variable
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem held_out (hk : HKR S w) (se : SingleCPA S w) (showBox : Bool)
    (n k : ℕ → ℕ) (hn : ComputableInPolyTime n encUnary encUnary)
    (h : ComputableInPolyTime k encUnary encUnary) (hf : Uniform f) :
    ∃ ε, Negligible ε ∧
      ∀ i : ℕ → Row × W → ℕ, (∀ z x, i z x ≤ k z) →
      ∀ z L : ℕ, 0 < L →
        validation (after (labels p)) (loaded (rows p) (projection showBox) (pack (labels p) n))
          (view (projection showBox)) f i z L ≤ 1/(L:ℝ) + (ε z : ℝ) := by
  obtain ⟨ε,he,all⟩ := train_batch p hk se showBox n k hn h f hf
  refine ⟨ε,he,fun i hi z L hL ↦ ?_⟩
  exact (validation_le _ _ _ _ i z hL).trans
    (add_le_add_right (NNReal.coe_le_coe.mpr (all i hi z)) _)

theorem holdout_transfer (hk : HKR S w) (se : SingleCPA S w) (showBox : Bool)
    (n k : ℕ → ℕ) (hn : ComputableInPolyTime n encUnary encUnary)
    (h : ComputableInPolyTime k encUnary encUnary) (hf : Uniform f) :
    ∃ ε, Negligible ε ∧
      ∀ i : ℕ → Row × W → ℕ, (∀ z x, i z x ≤ k z) →
      ∀ (D : Reader) (z : ℕ),
        (score (rows p) full (labels p) D z : ℝ) ≤
          2 * (complete D p z 2 -
            validation (after (labels p)) (loaded (rows p) (projection showBox) (pack (labels p) n))
              (view (projection showBox)) f i z 2) + (ε z : ℝ) := by
  obtain ⟨ε,he,all⟩ := train_batch p hk se showBox n k hn h f hf
  refine ⟨ε,he,fun i hi D z ↦ ?_⟩
  rw [completion_two, validation_eq _ _ _ _ _ z (by decide : 0 < 2)]
  push_cast
  linarith [NNReal.coe_le_coe.mpr (all i hi z)]

end JointRows.Trained
