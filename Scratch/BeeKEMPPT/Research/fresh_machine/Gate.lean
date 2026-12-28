module

public import Scratch.BeeKEMPPT.Research.fresh_machine.Online

@[expose] public section

noncomputable section

namespace JointRows.Trained

open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM
open scoped NNReal

def chance (x y : ℝ) := x / (x+y)

theorem chance_range {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ chance x y ∧ chance x y ≤ 1 := by
  unfold chance
  constructor
  · positivity
  · rcases eq_or_lt_of_le (add_nonneg hx hy) with h|h
    · rw [← h, div_zero]
      exact zero_le_one
    · exact (div_le_one h).mpr (le_add_of_nonneg_right hy)

theorem chance_identity {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x+y) * chance x y = x := by
  rcases eq_or_lt_of_le (add_nonneg hx hy) with h|h
  · rw [← h, zero_mul]
    linarith
  · unfold chance
    field_simp

def given (a b x y : ℝ) := if a+b = 0 then 0 else chance x y

theorem given_range (a b : ℝ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ given a b x y ∧ given a b x y ≤ 1 := by
  rw [given]
  split
  · exact ⟨le_rfl, zero_le_one⟩
  · exact chance_range hx hy

theorem drop_cost {a b x y : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |given a b a b - given a b x y| ≤
      (2/(a+b)) * ((|x-a| + |y-b|)/2) := by
  rw [given, given]
  split
  next h => simp [h]
  next h =>
    have pos : 0 < a+b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm h)
    have q := chance_range hx hy
    have e : (a+b) * (chance a b - chance x y) =
        (a-x)*(1-chance x y) + (y-b)*chance x y := by
      linarith [chance_identity ha hb,chance_identity hx hy]
    apply le_of_mul_le_mul_left _ pos
    rw [← abs_of_pos pos, ← abs_mul, e, abs_of_pos pos]
    have l := abs_add_le ((a-x)*(1-chance x y)) ((y-b)*chance x y)
    rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr q.2), abs_of_nonneg q.1,
      abs_sub_comm a x] at l
    have r : (a+b)*(2/(a+b)*((|x-a|+|y-b|)/2)) = |x-a|+|y-b| := by field_simp
    rw [r]
    exact l.trans (add_le_add
      (mul_le_of_le_one_right (abs_nonneg _) (sub_le_self _ q.1))
      (mul_le_of_le_one_right (abs_nonneg _) q.2))

variable {k : ℕ}

def weighted (p c : Fin (k+1) → ℝ) : Controller k → ℝ
  | .done _ => 0
  | .ask i a b => c i + p i * weighted p c a + (1-p i) * weighted p c b

theorem weighted_pos (p c : Fin (k+1) → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hc : ∀ i, 0 ≤ c i)
    (a : Controller k) : 0 ≤ weighted p c a := by
  induction a with
  | done => exact le_rfl
  | ask i a b ha hb =>
    rw [weighted]
    exact add_nonneg (add_nonneg (hc _) (mul_nonneg (hp i).1 ha))
      (mul_nonneg (sub_nonneg.mpr (hp i).2) hb)

theorem weighted_bound (p q c : Fin (k+1) → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
    {d : ℝ} (hd : ∀ i, |p i - q i| ≤ c i * d) (a : Controller k) :
    |reward p a - reward q a| ≤ weighted p c a * d := by
  induction a with
  | done b => simp [reward, weighted]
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
    rw [e, weighted]
    refine (abs_add_le _ _).trans ?_
    refine (add_le_add_left (abs_add_le _ _) _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg h1]
    have w := mul_le_of_le_one_right (abs_nonneg (p i-q i)) h
    linarith [hd i, mul_le_mul_of_nonneg_left ha h0, mul_le_mul_of_nonneg_left hb h1]

variable (s : Sample) (yes no : Menu)

def gate (k : ℕ) (p : ℕ × W) (b : Bool) (i : Fin (k+1)) : ℝ :=
  given (answer s yes k p false i) (answer s no k p false i)
    (answer s yes k p b i) (answer s no k p b i)

def tariff (k : ℕ) (p : ℕ × W) (i : Fin (k+1)) : ℝ :=
  2 / (answer s yes k p false i + answer s no k p false i)

def width2 (k : ℕ) (p : ℕ × W) : ℝ :=
  (width s yes k p + width s no k p)/2

theorem gate_range (k : ℕ) (p : ℕ × W) (b : Bool) (i : Fin (k+1)) :
    0 ≤ gate s yes no k p b i ∧ gate s yes no k p b i ≤ 1 :=
  given_range _ _ (valid_mass _ _).1 (valid_mass _ _).1

theorem tariff_nonneg (k : ℕ) (p : ℕ × W) (i : Fin (k+1)) :
    0 ≤ tariff s yes no k p i :=
  div_nonneg (by norm_num) (add_nonneg (valid_mass _ _).1 (valid_mass _ _).1)

theorem gate_change (k : ℕ) (p : ℕ × W) (i : Fin (k+1)) :
    |gate s yes no k p false i - gate s yes no k p true i| ≤
      tariff s yes no k p i * width2 s yes no k p := by
  unfold gate width2
  refine (drop_cost (valid_mass _ _).1 (valid_mass _ _).1
    (valid_mass _ _).1 (valid_mass _ _).1).trans ?_
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (add_le_add (width_max _ _ _ _ _) (width_max _ _ _ _ _)) (by norm_num))
    (tariff_nonneg _ _ _ _ _ _)

theorem width_range (k : ℕ) (p : ℕ × W) :
    0 ≤ width s yes k p ∧ width s yes k p ≤ 1 :=
  ⟨abs_nonneg _,abs_bias _ _ _⟩

theorem width2_range (k : ℕ) (p : ℕ × W) :
    0 ≤ width2 s yes no k p ∧ width2 s yes no k p ≤ 1 := by
  obtain ⟨a,b⟩ := width_range s yes k p
  obtain ⟨c,d⟩ := width_range s no k p
  unfold width2
  constructor <;> linarith

def expense (p : ℕ × W) (a : Controller k) : ℝ :=
  weighted (gate s yes no k p false) (tariff s yes no k p) a

def discrepancy (p : ℕ × W) (a : Controller k) : ℝ :=
  |reward (gate s yes no k p false) a - reward (gate s yes no k p true) a|

theorem discrepancy_le (p : ℕ × W) (a : Controller k) :
    discrepancy s yes no p a ≤ expense s yes no p a * width2 s yes no k p :=
  weighted_bound _ _ _ (gate_range _ _ _ _ _ _) (gate_range _ _ _ _ _ _)
    (gate_change _ _ _ _ _) _

theorem discrepancy_range (p : ℕ × W) (a : Controller k) :
    0 ≤ discrepancy s yes no p a ∧ discrepancy s yes no p a ≤ 1 :=
  ⟨abs_nonneg _, within (reward_range _ (gate_range _ _ _ _ _ _) _)
    (reward_range _ (gate_range _ _ _ _ _ _) _)⟩

theorem expense_nonneg (p : ℕ × W) (a : Controller k) :
    0 ≤ expense s yes no p a :=
  weighted_pos _ _ (gate_range _ _ _ _ _ _) (tariff_nonneg _ _ _ _ _) _

variable {X : ℕ → Type} (μ : ∀ z, PMF (X z)) (v : ∀ z, X z → W)
    (size B : ℕ → ℕ)

def Allowed (A : ∀ z, X z → Controller (size z)) (z : ℕ) : Prop :=
  let n := fun x ↦ expense s yes no (z,v z x) (A z x)
  Integrable (μ z) n ∧ avg (μ z) n ≤ B z

def Payment (A : ∀ z, X z → Controller (size z)) (z : ℕ) : ℝ :=
  avg (μ z) fun x ↦ discrepancy s yes no (z,v z x) (A z x)

theorem avg_width2 (z : ℕ) :
    avg (μ z) (fun x ↦ width2 s yes no (size z) (z,v z x)) ≤
      avg (μ z) (fun x ↦ width s yes (size z) (z,v z x)) +
      avg (μ z) (fun x ↦ width s no (size z) (z,v z x)) := by
  have h (f : Menu) : Integrable (μ z) (fun x ↦ width s f (size z) (z,v z x)) :=
    PMF.summable_toReal_mul_of_abs_le _ _ (C := 1) (fun x _ ↦ by
      rw [abs_of_nonneg (width_range _ _ _ _).1]
      exact (width_range _ _ _ _).2)
  have q : Integrable (μ z) (fun x ↦ width2 s yes no (size z) (z,v z x)) :=
    PMF.summable_toReal_mul_of_abs_le _ _ (C := 1) (fun x _ ↦ by
      rw [abs_of_nonneg (width2_range _ _ _ _ _).1]
      exact (width2_range _ _ _ _ _).2)
  unfold avg
  rw [← (h yes).tsum_add (h no)]
  apply q.tsum_le_tsum _ ((h yes).add (h no))
  intro x
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
  unfold width2
  exact div_le_self (add_nonneg (width_range _ _ _ _).1 (width_range _ _ _ _).1) (by norm_num)

theorem width_small (hs : Ready s) (h : Secure μ v s)
    (hk : ComputableInPolyTime size encUnary encUnary) (hf : Uniform yes) :
    ∃ η, Negligible η ∧
      ∀ z, avg (μ z) (fun x ↦ width s yes (size z) (z,v z x)) ≤ (η z : ℝ) := by
  obtain ⟨ε,he,all⟩ := secure_selection μ v s size yes hs h hk hf
  refine ⟨_,he.sqrt,fun z ↦ ?_⟩
  rw [Real.coe_sqrt]
  apply Real.le_sqrt_of_sq_le
  exact (rms_width s yes μ v size z).trans (NNReal.coe_le_coe.mpr
    (all _ (fun _ _ ↦ Nat.le_of_lt_succ (Fin.isLt _)) z))

theorem conditional_control (hs : Ready s) (h : Secure μ v s)
    (hk : ComputableInPolyTime size encUnary encUnary) (hy : Uniform yes) (hn : Uniform no)
    (hp : PolynomiallyBounded B) (hB : ∀ z, 0 < B z) :
    ∃ η, Negligible η ∧
      ∀ A : ∀ z, X z → Controller (size z),
      ∀ z, Allowed s yes no μ v size B A z → Payment s yes no μ v size A z ≤ (η z : ℝ) := by
  obtain ⟨ε,hε,w⟩ := width_small s yes μ v size hs h hk hy
  obtain ⟨δ,hδ,r⟩ := width_small s no μ v size hs h hk hn
  refine ⟨_,((hε.add hδ).polynomiallyBounded_mul hp).sqrt,fun A z cost ↦ ?_⟩
  have u := avg_control (μ z)
    (fun x ↦ discrepancy s yes no (z,v z x) (A z x))
    (fun x ↦ expense s yes no (z,v z x) (A z x))
    (fun x ↦ width2 s yes no (size z) (z,v z x))
    (Nat.cast_pos.mpr (hB z))
    (fun _ ↦ discrepancy_range _ _ _ _ _) (fun _ ↦ expense_nonneg _ _ _ _ _) cost.1 cost.2
    (fun _ ↦ width2_range _ _ _ _ _) (fun _ ↦ discrepancy_le _ _ _ _ _)
  rw [Real.coe_sqrt, NNReal.coe_mul, NNReal.coe_natCast, Pi.add_apply, NNReal.coe_add]
  apply Real.le_sqrt_of_sq_le
  exact u.trans (mul_le_mul_of_nonneg_left
    ((avg_width2 s yes no μ v size z).trans (add_le_add (w z) (r z))) (Nat.cast_nonneg _))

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

theorem conditional_labels (hk : HKR S w) (se : SingleCPA S w) (showBox : Bool)
    (t : Train) (ht : Valid t) (hs : ComputableInPolyTime size encUnary encUnary)
    (hy : Uniform yes) (hn : Uniform no) (hp : PolynomiallyBounded B) (hB : ∀ z, 0 < B z) :
    ∃ η, Negligible η ∧
      ∀ A : ∀ z, Row × W → Controller (size z),
      ∀ z, Allowed (after (labels p)) yes no (loaded (rows p) (projection showBox) t)
        (view (projection showBox)) size B A z →
      Payment (after (labels p)) yes no (loaded (rows p) (projection showBox) t)
        (view (projection showBox)) size A z ≤ (η z : ℝ) :=
  conditional_control _ _ _ _ _ _ _ (after_ready _ (ready p))
    (secure _ _ _ _ ht (projected_secure p hk se showBox)) hs hy hn hp hB

theorem conditional_batches (hk : HKR S w) (se : SingleCPA S w) (showBox : Bool)
    (n : ℕ → ℕ) (hn : ComputableInPolyTime n encUnary encUnary)
    (t : Train) (ht : Valid t) (hs : ComputableInPolyTime size encUnary encUnary)
    (hy : Uniform yes) (hr : Uniform no) (hp : PolynomiallyBounded B) (hB : ∀ z, 0 < B z) :
    ∃ η, Negligible η ∧
      ∀ A : ∀ z, Row × W → Controller (size z),
      ∀ z, Allowed (after (batch (labels p) n)) yes no (loaded (rows p) (projection showBox) t)
        (view (projection showBox)) size B A z →
      Payment (after (batch (labels p) n)) yes no (loaded (rows p) (projection showBox) t)
        (view (projection showBox)) size A z ≤ (η z : ℝ) :=
  conditional_control _ _ _ _ _ _ _ (after_ready _ (batch_ready _ _ (ready p) hn))
    (secure _ _ _ _ ht (orientation_secure n p hk se showBox hn)) hs hy hr hp hB

end JointRows.Trained
