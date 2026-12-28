module

public import Scratch.BeeKEMPPT.Research.fresh_machine.Batch
public import CslibFrontier.Probability.PMF.Bool
public import Mathlib.Data.Finset.Max

@[expose] public section

noncomputable section

namespace JointRows.Trained

open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM
open scoped NNReal

inductive Controller (k : ℕ) where
  | done (answer : Bool)
  | ask (i : Fin (k+1)) (yes no : Controller k)

variable {k : ℕ}

def reward (p : Fin (k+1) → ℝ) : Controller k → ℝ
  | .done b => if b then 1 else 0
  | .ask i a b => p i * reward p a + (1-p i) * reward p b

def uses (p : Fin (k+1) → ℝ) : Controller k → ℝ
  | .done _ => 0
  | .ask i a b => 1 + p i * uses p a + (1-p i) * uses p b

theorem reward_range (p : Fin (k+1) → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (a : Controller k) : 0 ≤ reward p a ∧ reward p a ≤ 1 := by
  induction a with
  | done b => cases b <;> simp [reward]
  | ask i a b ha hb =>
    have h0 := (hp i).1
    have h1 := sub_nonneg.mpr (hp i).2
    rw [reward]
    constructor
    · exact add_nonneg (mul_nonneg h0 ha.1) (mul_nonneg h1 hb.1)
    · linarith [mul_le_of_le_one_right h0 ha.2, mul_le_of_le_one_right h1 hb.2]

theorem uses_pos (p : Fin (k+1) → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (a : Controller k) : 0 ≤ uses p a := by
  induction a with
  | done => exact le_rfl
  | ask i a b ha hb =>
    rw [uses]
    exact add_nonneg (add_nonneg zero_le_one (mul_nonneg (hp i).1 ha))
      (mul_nonneg (sub_nonneg.mpr (hp i).2) hb)

theorem within {x y : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) :
    |x-y| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]

theorem tree_bound (p q : Fin (k+1) → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
    {d : ℝ} (hd : ∀ i, |p i - q i| ≤ d) (a : Controller k) :
    |reward p a - reward q a| ≤ uses p a * d := by
  induction a with
  | done b => simp [reward, uses]
  | ask i a b ha hb =>
    have h0 := (hp i).1
    have h1 := sub_nonneg.mpr (hp i).2
    have h := within (reward_range q hq a) (reward_range q hq b)
    have e : reward p (.ask i a b) - reward q (.ask i a b) =
        p i * (reward p a - reward q a) +
        (1-p i) * (reward p b - reward q b) +
        (p i-q i) * (reward q a - reward q b) := by
      rw [reward,reward]
      ring
    rw [e, uses]
    refine (abs_add_le _ _).trans ?_
    refine (add_le_add_left (abs_add_le _ _) _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg h1]
    have w := mul_le_of_le_one_right (abs_nonneg (p i-q i)) h
    linarith [hd i, mul_le_mul_of_nonneg_left ha h0, mul_le_mul_of_nonneg_left hb h1]

variable {Y : Type}

def avg (μ : PMF Y) (f : Y → ℝ) : ℝ := ∑' y, (μ y).toReal * f y

def Integrable (μ : PMF Y) (f : Y → ℝ) : Prop :=
  Summable fun y ↦ (μ y).toReal * f y

theorem avg_nonneg (μ : PMF Y) {f : Y → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ avg μ f :=
  tsum_nonneg fun x ↦ mul_nonneg ENNReal.toReal_nonneg (h x)

theorem envelope {x n d u b : ℝ} (nx : 0 ≤ n) (dx : 0 ≤ d) (le : x^2 ≤ n*d) :
    2*b*u*x ≤ u^2*n + b^2*d := by
  have left : 0 ≤ u^2*n := mul_nonneg (sq_nonneg _) nx
  have right : 0 ≤ b^2*d := mul_nonneg (sq_nonneg _) dx
  apply le_of_sq_le_sq _ (add_nonneg left right)
  nlinarith only [sq_nonneg (u^2*n - b^2*d),
    mul_le_mul_of_nonneg_left le (sq_nonneg (b*u))]

theorem avg_control (μ : PMF Y) (x n d : Y → ℝ) {B : ℝ} (hB : 0 < B)
    (hx : ∀ y, 0 ≤ x y ∧ x y ≤ 1)
    (hn : ∀ y, 0 ≤ n y) (hi : Integrable μ n) (budget : avg μ n ≤ B)
    (hd : ∀ y, 0 ≤ d y ∧ d y ≤ 1) (bound : ∀ y, x y ≤ n y * d y) :
    (avg μ x)^2 ≤ B * avg μ d := by
  let u := avg μ x
  have fx : Integrable μ x :=
    PMF.summable_toReal_mul_of_abs_le _ _ (C := 1) fun y _ ↦ by
      rw [abs_of_nonneg (hx y).1]
      exact (hx y).2
  have fd : Integrable μ d :=
    PMF.summable_toReal_mul_of_abs_le _ _ (C := 1) fun y _ ↦ by
      rw [abs_of_nonneg (hd y).1]
      exact (hd y).2
  have s := (hi.mul_left (u^2)).add (fd.mul_left (B^2))
  have sum : 2*B*u * avg μ x ≤ u^2 * avg μ n + B^2 * avg μ d := by
    unfold avg
    rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left,
      ← (hi.mul_left _).tsum_add (fd.mul_left _)]
    refine (fx.mul_left _).tsum_le_tsum ?_ s
    intro y
    have x2 := (sq_le (hx y).1 (hx y).2).trans (bound y)
    have h := mul_le_mul_of_nonneg_left
      (envelope (u := u) (b := B) (hn y) (hd y).1 x2) (ENNReal.toReal_nonneg (a := μ y))
    linarith
  apply le_of_mul_le_mul_left _ hB
  have e := mul_le_mul_of_nonneg_left budget (sq_nonneg u)
  change B * u^2 ≤ _
  change 2*B*u*u ≤ _ at sum
  linarith

theorem avg_rms (μ : PMF Y) (d : Y → ℝ) (hd : ∀ y, 0 ≤ d y ∧ d y ≤ 1) :
    (avg μ d)^2 ≤ avg μ (fun y ↦ (d y)^2) :=
  PMF.sq_tsum_toReal_mul_le μ (C := 1) fun y _ ↦ by
    rw [abs_of_nonneg (hd y).1]
    exact (hd y).2

def run (respond : Fin (k+1) → ProbComp Bool) : Controller k → ProbComp Bool
  | .done b => pure b
  | .ask i a b => do
    if ← respond i then run respond a else run respond b

def mass (respond : Fin (k+1) → ProbComp Bool) (i : Fin (k+1)) :=
  (ProbComp.eval (respond i) true).toReal

theorem valid_mass (respond : Fin (k+1) → ProbComp Bool) (i : Fin (k+1)) :
    0 ≤ mass respond i ∧ mass respond i ≤ 1 := by
  exact ⟨ENNReal.toReal_nonneg,
    ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simp [PMF.coe_le_one])⟩

theorem run_value (respond : Fin (k+1) → ProbComp Bool) (a : Controller k) :
    (ProbComp.eval (run respond a) true).toReal = reward (mass respond) a := by
  induction a with
  | done b => cases b <;> simp [reward, run, PMF.pure_apply]
  | ask i a b ha hb =>
    rw [run, ProbComp.eval_bind, PMF.bind_apply_toReal_tsum, tsum_bool, reward]
    simp only [Bool.false_eq_true, ite_true, ite_false, ha, hb,
      PMF.toReal_false_eq_one_sub, mass]
    ring

variable (s : Sample) (f : Menu)

def respondent (k : ℕ) (p : ℕ × W) (b : Bool) (i : Fin (k+1)) :=
  trial s (atRow f i.val) b p

def answer (k : ℕ) (p : ℕ × W) (b : Bool) : Fin (k+1) → ℝ :=
  mass (respondent s f k p b)

def greatest (k : ℕ) (p : ℕ × W) : Fin (k+1) :=
  Classical.choose <| Finset.exists_max_image Finset.univ
    (fun i : Fin (k+1) ↦ |bias s (atRow f i.val) p|) Finset.univ_nonempty

def width (k : ℕ) (p : ℕ × W) : ℝ := |bias s (atRow f (greatest s f k p).val) p|

theorem width_max (k : ℕ) (p : ℕ × W) (i : Fin (k+1)) :
    |answer s f k p true i - answer s f k p false i| ≤ width s f k p :=
  (Classical.choose_spec <| Finset.exists_max_image Finset.univ
    (fun i : Fin (k+1) ↦ |bias s (atRow f i.val) p|) Finset.univ_nonempty).2 i
    (Finset.mem_univ _)

def effect (p : ℕ × W) (a : Controller k) : ℝ :=
  |(ProbComp.eval (run (respondent s f k p true) a) true).toReal -
   (ProbComp.eval (run (respondent s f k p false) a) true).toReal|

def count (p : ℕ × W) (a : Controller k) : ℝ := uses (answer s f k p true) a

theorem effect_range (p : ℕ × W) (a : Controller k) :
    0 ≤ effect s f p a ∧ effect s f p a ≤ 1 := by
  unfold effect
  rw [run_value,run_value]
  exact ⟨abs_nonneg _, within (reward_range _ (valid_mass _) _) (reward_range _ (valid_mass _) _)⟩

theorem limited (p : ℕ × W) (a : Controller k) :
    effect s f p a ≤ count s f p a * width s f k p := by
  unfold effect
  rw [run_value,run_value]
  exact tree_bound _ _ (valid_mass _) (valid_mass _) (width_max s f k p) a

variable {X : ℕ → Type} (μ : ∀ z, PMF (X z)) (v : ∀ z, X z → W)
    (size B : ℕ → ℕ)

def Cost (A : ∀ z, X z → Controller (size z)) (z : ℕ) : Prop :=
  let n := fun x ↦ count s f (z,v z x) (A z x)
  Integrable (μ z) n ∧ avg (μ z) n ≤ B z

def Total (A : ∀ z, X z → Controller (size z)) (z : ℕ) : ℝ :=
  avg (μ z) fun x ↦ effect s f (z,v z x) (A z x)

theorem control (A : ∀ z, X z → Controller (size z)) (z : ℕ)
    (hB : 0 < B z) (h : Cost s f μ v size B A z) :
    (Total s f μ v size A z)^2 ≤ B z *
      avg (μ z) (fun x ↦ width s f (size z) (z,v z x)) := by
  exact avg_control (μ z) (fun x ↦ effect s f (z,v z x) (A z x))
    (fun x ↦ count s f (z,v z x) (A z x)) _ (Nat.cast_pos.mpr hB)
    (fun x ↦ effect_range _ _ _ _) (fun x ↦ uses_pos _ (valid_mass _) _)
    h.1 h.2 (fun x ↦ ⟨abs_nonneg _,abs_bias _ _ _⟩) (fun x ↦ limited _ _ _ _)

theorem rms_width (z : ℕ) :
    (avg (μ z) (fun x ↦ width s f (size z) (z,v z x)))^2 ≤
      (selectedScore μ v s f (fun j x ↦ (greatest s f (size j) (j,v j x)).val) z : ℝ) := by
  have u := avg_rms (μ z) (fun x ↦ width s f (size z) (z,v z x))
    (fun _ ↦ ⟨abs_nonneg _, abs_bias _ _ _⟩)
  simp only [width, sq_abs] at u
  exact u

theorem adaptive (hs : Ready s) (h : Secure μ v s)
    (hk : ComputableInPolyTime size encUnary encUnary) (hf : Uniform f)
    (hp : PolynomiallyBounded B) (hB : ∀ z, 0 < B z) :
    ∃ η, Negligible η ∧
      ∀ A : ∀ z, X z → Controller (size z),
      ∀ z, Cost s f μ v size B A z → Total s f μ v size A z ≤ (η z : ℝ) := by
  obtain ⟨ε,he,all⟩ := secure_selection μ v s size f hs h hk hf
  refine ⟨_,(he.sqrt.polynomiallyBounded_mul hp).sqrt,fun A z cost ↦ ?_⟩
  have top := all (fun i x ↦ (greatest s f (size i) (i,v i x)).val)
    (fun i x ↦ Nat.le_of_lt_succ (Fin.isLt _)) z
  have u := (rms_width s f μ v size z).trans (NNReal.coe_le_coe.mpr top)
  rw [Real.coe_sqrt, NNReal.coe_mul, NNReal.coe_natCast, Real.coe_sqrt]
  apply Real.le_sqrt_of_sq_le
  exact (control s f μ v size B A z (hB z) cost).trans
    (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le u) (Nat.cast_nonneg _))

open Proofs.BeeKEM (Suite)
open Proofs.BeeKEM.Security.PPT Proofs.BeeKEM.Security.PPT.Frontier
open Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Bee

variable {P : ℕ → Suite} {bits m q r : ℕ → ℕ} {S : Setup P bits} {w : Wire P}
    (p : Inputs S w m q r)
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem online_labels (hk : HKR S w) (se : SingleCPA S w) (showBox : Bool)
    (t : Train) (ht : Valid t) (hs : ComputableInPolyTime size encUnary encUnary)
    (hf : Uniform f) (hp : PolynomiallyBounded B) (hB : ∀ z, 0 < B z) :
    ∃ η, Negligible η ∧
      ∀ A : ∀ z, Row × W → Controller (size z),
      ∀ z, Cost (after (labels p)) f (loaded (rows p) (projection showBox) t)
        (view (projection showBox)) size B A z →
      Total (after (labels p)) f (loaded (rows p) (projection showBox) t)
        (view (projection showBox)) size A z ≤ (η z : ℝ) :=
  adaptive _ _ _ _ _ _ (after_ready _ (ready p))
    (secure _ _ _ _ ht (projected_secure p hk se showBox)) hs hf hp hB

theorem online_batches (hk : HKR S w) (se : SingleCPA S w) (showBox : Bool)
    (n : ℕ → ℕ) (hn : ComputableInPolyTime n encUnary encUnary)
    (t : Train) (ht : Valid t) (hs : ComputableInPolyTime size encUnary encUnary)
    (hf : Uniform f) (hp : PolynomiallyBounded B) (hB : ∀ z, 0 < B z) :
    ∃ η, Negligible η ∧
      ∀ A : ∀ z, Row × W → Controller (size z),
      ∀ z, Cost (after (batch (labels p) n)) f (loaded (rows p) (projection showBox) t)
        (view (projection showBox)) size B A z →
      Total (after (batch (labels p) n)) f (loaded (rows p) (projection showBox) t)
        (view (projection showBox)) size A z ≤ (η z : ℝ) :=
  adaptive _ _ _ _ _ _ (after_ready _ (batch_ready _ _ (ready p) hn))
    (secure _ _ _ _ ht (orientation_secure n p hk se showBox hn)) hs hf hp hB

end JointRows.Trained
