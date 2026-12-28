module

public import Scratch.BeeKEMPPT.Research.fresh_machine.Conditioned

@[expose] public section

noncomputable section

namespace JointRows.Trained.Branches

open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM
open Proofs.BeeKEM (Suite)
open Proofs.BeeKEM.Security.PPT Proofs.BeeKEM.Security.PPT.Frontier
open Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Fields (pair left left_pair)
open Bee
open scoped NNReal

variable {k : ℕ}

def impact (pick : W → Idx k) (r : Idx k → ℝ) (g : W → ℝ) (n : ℕ) (h : W) :=
  value pick r g n (h ++ [true]) - value pick r g n (h ++ [false])

theorem impact_bound (pick : W → Idx k) (r : Idx k → ℝ) (g : W → ℝ)
    (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1) (hg : ∀ h, 0 ≤ g h ∧ g h ≤ 1) (n : ℕ) (h : W) :
    |impact pick r g n h| ≤ 1 :=
  within (value_range _ _ _ hr hg n _) (value_range _ _ _ hr hg n _)

def calibration (pick : W → Idx k) (r : Idx k → ℝ) (g : W → ℝ) :
    W → W → ℝ
  | [], _ => 0
  | b :: t, h =>
    ((if b then 1 else 0) - r (pick h)) * impact pick r g t.length h +
      calibration pick r g t (h ++ [b])

theorem telescoping (pick : W → Idx k) (r : Idx k → ℝ) (g : W → ℝ) (u h : W) :
    calibration pick r g u h = g (h ++ u) - value pick r g u.length h := by
  induction u generalizing h with
  | nil => simp [calibration, value]
  | cons b t ih =>
    rw [calibration, ih, impact, List.length_cons, value, List.append_assoc,
      List.singleton_append]
    cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> ring

variable {P : ℕ → Suite} {bits m q r : ℕ → ℕ} {S : Setup P bits} {w : Wire P}
    (p : Inputs S w m q r) (showBox : Bool) (size : ℕ → ℕ) (yes no : Menu)

def authentic (z : ℕ) (x : Row) (y : W × W) : W :=
  p.program.share (z,left (full z x), y.2)

theorem authentic_length (z : ℕ) (x : Row) (y : W × W)
    (hx : x ∈ (rows p z).support) (hy : y ∈ (law p z).support) :
    (authentic p z x y).length = bits z := by
  simp only [rows, law, gen, ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList,
    BitString.uniformList, PMF.bind_bind, PMF.bind_map, Function.comp_def, PMF.pure_bind,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hx hy
  obtain ⟨a,_,f,_,m,_,u,_,rfl⟩ := hx
  obtain ⟨j,_,rfl⟩ := hy
  simp only [authentic, full, left_pair, p.good.keys z, p.good.share z, List.length_ofFn]

theorem real_law (d : Reader) (z : ℕ) (x : Row) :
    success (trial (labels p) d true (z,full z x)) =
      avg (law p z) (fun y ↦ expected d z x y (authentic p z x y)) := by
  simp only [success, trial, labels, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.bind_bind, PMF.pure_bind, ite_true, PMF.bind_const]
  rw [PMF.bind_apply_toReal_tsum]
  rfl

def rates (A : Rule size) (z : ℕ) (x : Row) :=
  tilt (law p z) (labels p) yes no (A z x) (z,projection showBox z x) (bits z)

def correctionMean (A : Rule size) (d : Reader) (z : ℕ) (x : Row) :=
  avg (law p z) (fun y ↦ calibration (A z x y) (rates p showBox size yes no A z x)
    (expected d z x y) (authentic p z x y) [])

theorem correctionMean_eq (A : Rule size) (d : Reader) (z : ℕ) (x : Row)
    (hx : x ∈ (rows p z).support) :
    correctionMean p showBox size yes no A d z x =
      remainder p showBox size yes no A d z x := by
  let t := rates p showBox size yes no A z x
  have ht : ∀ i, 0 ≤ t i ∧ t i ≤ 1 := tilt_range _ _ _ _ _ _ _
  let f := fun y ↦ expected d z x y (authentic p z x y)
  let g := fun y ↦ value (A z x y) t (expected d z x y) (bits z) []
  have hf : Integrable (law p z) f := avg_integrable _ fun _ ↦ success_range _
  have hg : Integrable (law p z) g :=
    avg_integrable _ fun _ ↦ value_range _ _ _ ht (fun _ ↦ success_range _) _ _
  rw [remainder, real_law]
  change _ = avg (law p z) f - avg (law p z) g
  unfold correctionMean avg
  rw [← hf.tsum_sub hg]
  refine tsum_congr fun y ↦ ?_
  by_cases hy : y ∈ (law p z).support
  · dsimp only
    rw [telescoping, List.nil_append, authentic_length p z x y hx hy, mul_sub]
  · simp only [(PMF.apply_eq_zero_iff _ _).mpr hy, ENNReal.toReal_zero, zero_mul, sub_self]

theorem equal_energy (A : Rule size) (d : Reader) (z : ℕ) :
    energy (rows p z) (correctionMean p showBox size yes no A d z) =
      energy (rows p z) (remainder p showBox size yes no A d z) := by
  apply NNReal.eq
  refine tsum_congr fun x ↦ ?_
  by_cases hx : x ∈ (rows p z).support
  · rw [correctionMean_eq _ _ _ _ _ _ _ _ _ hx]
  · simp only [(PMF.apply_eq_zero_iff _ _).mpr hx, ENNReal.toReal_zero, zero_mul]

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem calibration_transfer (hk : HKR S w) (se : SingleCPA S w)
    (hs : ComputableInPolyTime size encUnary encUnary) (hy : Uniform yes) (hn : Uniform no) :
    ∃ ε, Negligible ε ∧ ∀ (A : Rule size) (d : Reader) (z : ℕ),
      |(energy (rows p z) (correctionMean p showBox size yes no A d z) : ℝ) -
        score (rows p) full (labels p) d z| ≤ (ε z : ℝ) := by
  obtain ⟨ε,he,all⟩ := conditional_transfer p showBox size yes no hk se hs hy hn
  exact ⟨_,he,fun A d z ↦ by rw [equal_energy]; exact all A d z⟩

theorem scalar_calibration (hk : HKR S w) (se : SingleCPA S w)
    (hs : ComputableInPolyTime size encUnary encUnary) (hy : Uniform yes) (hn : Uniform no)
    (A : Reader → Rule size) :
    Secure (rows p) full (labels p) ↔
      ∀ d : Reader, Fast d → Negligible
        (fun z ↦ energy (rows p z) (correctionMean p showBox size yes no (A d) d z)) := by
  simp_rw [equal_energy]
  exact scalar_conditional p showBox size yes no hk se hs hy hn A

end JointRows.Trained.Branches
