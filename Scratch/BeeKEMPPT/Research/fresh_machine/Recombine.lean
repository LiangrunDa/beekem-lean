module

public import Scratch.BeeKEMPPT.Research.fresh_machine.Online
public import Scratch.BeeKEMPPT.Research.fresh_machine.Residual
public import Proofs.BeeKEM.PPT.Frontier.MaskBits

@[expose] public section

noncomputable section

namespace JointRows.Trained

open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM
open Proofs.BeeKEM (Suite)
open Proofs.BeeKEM.Security.PPT Proofs.BeeKEM.Security.PPT.Frontier
open Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Fields (pair right right_pair readBit readBit_time)
open Bee
open scoped NNReal

def bitProbe : Menu := fun y ↦ pure (readBit (right y.2) y.1.2)

theorem bit_uniform : Uniform bitProbe := by
  have h := readBit_time
  unfold Uniform
  realize_ppt [bitProbe]

def assemble (f : ℕ → ProbComp Bool) : ℕ → ℕ → ProbComp W
  | 0, _ => pure []
  | n+1, i => do
    let b ← f i
    return b :: (← assemble f n (i+1))

def success (p : ProbComp Bool) := (ProbComp.eval p true).toReal

theorem success_range (p : ProbComp Bool) : 0 ≤ success p ∧ success p ≤ 1 :=
  ⟨ENNReal.toReal_nonneg,
    ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simp [PMF.coe_le_one])⟩

def testBits (f : ℕ → ProbComp Bool) (n i : ℕ) (d : W → ProbComp Bool) :=
  success (assemble f n i >>= d)

theorem test_step (f : ℕ → ProbComp Bool) (n i : ℕ) (d : W → ProbComp Bool) :
    testBits f (n+1) i d = success (f i) * testBits f n (i+1) (fun x ↦ d (true :: x)) +
      (1-success (f i)) * testBits f n (i+1) (fun x ↦ d (false :: x)) := by
  simp only [testBits, success, assemble, ProbComp.eval_bind, PMF.bind_bind, ProbComp.eval_pure,
    PMF.pure_bind]
  rw [PMF.bind_apply_toReal_tsum, tsum_bool, PMF.toReal_false_eq_one_sub]
  ring

theorem bit_control (f g : ℕ → ProbComp Bool) (n i : ℕ) (d : W → ProbComp Bool)
    {D : ℝ} (le : ∀ j, i ≤ j → j < i+n → |success (f j) - success (g j)| ≤ D) :
    |testBits f n i d - testBits g n i d| ≤ n * D := by
  induction n generalizing i d with
  | zero => simp [testBits, assemble]
  | succ n ih =>
    let a := fun x ↦ d (true :: x)
    let b := fun x ↦ d (false :: x)
    have ha := ih (i+1) a (fun j l r ↦ le j (by omega) (by omega))
    have hb := ih (i+1) b (fun j l r ↦ le j (by omega) (by omega))
    have h0 := (success_range (f i)).1
    have h1 := sub_nonneg.mpr (success_range (f i)).2
    have hq : |testBits g n (i+1) a - testBits g n (i+1) b| ≤ 1 :=
      within (success_range _) (success_range _)
    have e : testBits f (n+1) i d - testBits g (n+1) i d =
        success (f i) * (testBits f n (i+1) a - testBits g n (i+1) a) +
        (1-success (f i)) * (testBits f n (i+1) b - testBits g n (i+1) b) +
        (success (f i) - success (g i)) * (testBits g n (i+1) a - testBits g n (i+1) b) := by
      rw [test_step, test_step]
      dsimp only [a,b]
      ring
    rw [e, Nat.cast_succ]
    refine (abs_add_le _ _).trans ?_
    refine (add_le_add_left (abs_add_le _ _) _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg h1]
    have h := mul_le_of_le_one_right (abs_nonneg (success (f i) - success (g i))) hq
    linarith [le i le_rfl (by omega), mul_le_mul_of_nonneg_left ha h0,
      mul_le_mul_of_nonneg_left hb h1]

theorem uniform_bit (n j : ℕ) (hj : j < n) :
    (ProbComp.eval (BitString.sampleList n)).bind
      (fun x ↦ PMF.pure (readBit x j)) = ProbComp.eval (ProbComp.uniform Bool) := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero =>
      simp only [BitString.sampleList, ProbComp.eval_bind, PMF.bind_bind, ProbComp.eval_pure,
        PMF.pure_bind]
      change (ProbComp.eval (ProbComp.uniform Bool)).bind
        (fun b ↦ (ProbComp.eval (BitString.sampleList n)).bind
          (fun _ ↦ PMF.pure b)) = _
      simp
    | succ j =>
      simp only [BitString.sampleList, ProbComp.eval_bind, PMF.bind_bind, ProbComp.eval_pure,
        PMF.pure_bind]
      change (ProbComp.eval (ProbComp.uniform Bool)).bind
        (fun _ ↦ (ProbComp.eval (BitString.sampleList n)).bind
          (fun x ↦ PMF.pure (readBit x j))) = _
      rw [PMF.bind_const, ih _ (by omega)]

theorem assemble_uniform (f : ℕ → ProbComp Bool) (n i : ℕ)
    (good : ∀ j, i ≤ j → j < i+n → ProbComp.eval (f j) = ProbComp.eval (ProbComp.uniform Bool)) :
    ProbComp.eval (assemble f n i) = ProbComp.eval (BitString.sampleList n) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [assemble,BitString.sampleList]
    simp only [ProbComp.eval_bind, good i le_rfl (by omega), ih (i+1)
      (fun j l r ↦ good j (by omega) (by omega))]

variable {P : ℕ → Suite} {bits m q r : ℕ → ℕ} {S : Setup P bits} {w : Wire P}
    (p : Inputs S w m q r)

def piece (b : Bool) (z : ℕ) (x : Row) (i : ℕ) : ProbComp Bool :=
  trial (labels p) (atRow bitProbe i) b (z,seen z x)

theorem random_piece (z : ℕ) (x : Row) (i : ℕ) (hi : i < bits z) :
    ProbComp.eval (piece p false z x i) = ProbComp.eval (ProbComp.uniform Bool) := by
  simp only [piece, trial, labels, atRow, bitProbe, ProbComp.eval_bind,
    Bool.false_eq_true, ite_false, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, right_pair,
    PMF.bind_const]
  exact uniform_bit _ _ hi

def attach (d : Reader) (z : ℕ) (x : Row) (t : W) : ProbComp Bool := do
  let y ← gen p z
  d ((z,full z x),pair y.1 t)

def recombined (d : Reader) (b : Bool) (z : ℕ) (x : Row) :=
  testBits (piece p b z x) (bits z) 0 (attach p d z x)

theorem false_exact (d : Reader) (z : ℕ) (x : Row) :
    recombined p d false z x =
      success (trial (labels p) d false (z,full z x)) := by
  have un := assemble_uniform (piece p false z x) (bits z) 0
    (fun j _ h ↦ random_piece p z x j (by omega))
  unfold recombined testBits success
  rw [ProbComp.eval_bind, un]
  simp only [attach, trial, labels, ProbComp.eval_bind, Bool.false_eq_true,
    ite_false, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  rw [PMF.bind_comm]

def drift (d : Reader) (z : ℕ) (x : Row) :=
  recombined p d true z x - recombined p d false z x

def residue (d : Reader) (z : ℕ) (x : Row) :=
  success (trial (labels p) d true (z,full z x)) - recombined p d true z x

theorem difference (d : Reader) (z : ℕ) (x : Row) :
    residue p d z x = bias (labels p) d (z,full z x) - drift p d z x := by
  rw [residue, drift, false_exact]
  change _ = (success _ - success _) - _
  ring

theorem drift_le (d : Reader) (z : ℕ) (x : Row) :
    |drift p d z x| ≤ bits z * width (labels p) bitProbe (bits z) (z,seen z x) := by
  apply bit_control
  intro j _ h
  exact width_max _ _ _ _ (⟨j,by omega⟩ : Fin (bits z+1))

theorem drift_unit (d : Reader) (z : ℕ) (x : Row) : |drift p d z x| ≤ 1 :=
  within (success_range _) (success_range _)

theorem drift_sq (d : Reader) (z : ℕ) :
    energy (rows p z) (drift p d z) ≤ ((bits z:ℝ≥0)^2) *
      selectedScore (rows p) seen (labels p) bitProbe
        (fun i x ↦ (greatest (labels p) bitProbe (bits i) (i,seen i x)).val) z := by
  let g := fun x ↦ bias (labels p) (atRow bitProbe
    (greatest (labels p) bitProbe (bits z) (z,seen z x)).val) (z,seen z x)
  apply NNReal.coe_le_coe.mp
  rw [NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_natCast]
  change (∑' x, (rows p z x).toReal * (drift p d z x)^2) ≤
    (bits z:ℝ)^2 * ∑' x, (rows p z x).toReal * (g x)^2
  rw [← tsum_mul_left]
  refine (sum_square _ _ (drift_unit p d z)).tsum_le_tsum ?_
    ((sum_square (rows p z) g (fun _ ↦ abs_bias _ _ _)).mul_left _)
  intro x
  rw [mul_left_comm ((bits z:ℝ)^2)]
  apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
  have h : |drift p d z x| ≤ (bits z:ℝ)*|g x| := drift_le p d z x
  simpa only [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) h 2

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem recombined_near (hk : HKR S w) (se : SingleCPA S w) :
    ∃ ε, Negligible ε ∧ ∀ (d : Reader) (z : ℕ),
      energy (rows p z) (drift p d z) ≤ ε z := by
  obtain ⟨ε,he,all⟩ := public_conditional p hk se bits p.size.secret bitProbe bit_uniform
  refine ⟨_, he.polynomiallyBounded_mul (p.size.secret.polynomiallyBounded.pow 2), ?_⟩
  intro d z
  simp only [Nat.cast_pow]
  exact (drift_sq p d z).trans (mul_le_mul_of_nonneg_left
    (all _ (fun i x ↦ Nat.le_of_lt_succ (Fin.isLt _)) z) (by positivity))

theorem recombined_transfer (hk : HKR S w) (se : SingleCPA S w) :
    ∃ ε, Negligible ε ∧ ∀ (d : Reader) (z : ℕ),
      |(energy (rows p z) (residue p d z) : ℝ) -
        score (rows p) full (labels p) d z| ≤ (ε z : ℝ) := by
  obtain ⟨ε,he,all⟩ := recombined_near p hk se
  refine ⟨_,(he.sqrt.add he.sqrt).add he.sqrt,?_⟩
  intro d z
  have h := energy_close (rows p z) (fun x ↦ bias (labels p) d (z,full z x))
    (drift p d z) (fun _ ↦ abs_bias _ _ _) (drift_unit p d z)
  rw [funext (difference p d z)]
  refine h.trans ?_
  have le := NNReal.coe_le_coe.mpr (NNReal.sqrt_le_sqrt.mpr (all d z))
  simp only [Pi.add_apply, NNReal.coe_add]
  linarith

theorem scalar_recombined (hk : HKR S w) (se : SingleCPA S w) :
    Secure (rows p) full (labels p) ↔
      ∀ d : Reader, Fast d → Negligible (fun z ↦ energy (rows p z) (residue p d z)) := by
  rw [scalar_iff]
  obtain ⟨ε,he,all⟩ := recombined_transfer p hk se
  constructor
  · intro sec d hd
    refine negligible_of_le ((sec d hd).add he) fun z ↦ ?_
    apply NNReal.coe_le_coe.mp
    rw [Pi.add_apply, NNReal.coe_add]
    linarith [(abs_le.mp (all d z)).2]
  · intro sec d hd
    refine negligible_of_le ((sec d hd).add he) fun z ↦ ?_
    apply NNReal.coe_le_coe.mp
    rw [Pi.add_apply, NNReal.coe_add]
    linarith [(abs_le.mp (all d z)).1]

end JointRows.Trained
