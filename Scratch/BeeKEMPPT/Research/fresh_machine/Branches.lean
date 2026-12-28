module

public import Scratch.BeeKEMPPT.Research.fresh_machine.Recombine
public import Scratch.BeeKEMPPT.Research.fresh_machine.Gate

@[expose] public section

noncomputable section

namespace JointRows.Trained.Branches

open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM Finset
open scoped NNReal

variable {k : ℕ}

abbrev Idx (k : ℕ) := Fin (k+1)

def value (pick : W → Idx k) (r : Idx k → ℝ) (g : W → ℝ) : ℕ → W → ℝ
  | 0, h => g h
  | n+1, h =>
    let b := r (pick h)
    b * value pick r g n (h ++ [true]) + (1-b) * value pick r g n (h ++ [false])

def occupancy (pick : W → Idx k) : ℕ → W → Idx k → ℝ
  | 0, _, _ => 0
  | n+1, h, i => (if pick h = i then 1 else 0) +
    (occupancy pick n (h ++ [true]) i + occupancy pick n (h ++ [false]) i) / 2

theorem value_range (pick : W → Idx k) (r : Idx k → ℝ) (g : W → ℝ)
    (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1) (hg : ∀ h, 0 ≤ g h ∧ g h ≤ 1) (n : ℕ) (h : W) :
    0 ≤ value pick r g n h ∧ value pick r g n h ≤ 1 := by
  induction n generalizing h with
  | zero => exact hg _
  | succ n ih =>
    obtain ⟨a,b⟩ := hr (pick h)
    obtain ⟨l,u⟩ := ih (h ++ [true])
    obtain ⟨m,v⟩ := ih (h ++ [false])
    rw [value]
    constructor
    · exact add_nonneg (mul_nonneg a l) (mul_nonneg (sub_nonneg.mpr b) m)
    · linarith [mul_le_of_le_one_right a u, mul_le_of_le_one_right (sub_nonneg.mpr b) v]

theorem occupancy_range (pick : W → Idx k) (n : ℕ) (h : W) (i : Idx k) :
    0 ≤ occupancy pick n h i ∧ occupancy pick n h i ≤ n := by
  induction n generalizing h with
  | zero => simp [occupancy]
  | succ n ih =>
    obtain ⟨a,b⟩ := ih (h ++ [true])
    obtain ⟨c,d⟩ := ih (h ++ [false])
    rw [occupancy, Nat.cast_succ]
    split <;> constructor <;> linarith

def fair (_ : Idx k) : ℝ := 1/2

theorem half_control {p a b c d : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) :
    |p*a+(1-p)*b - ((1/2)*c+(1-1/2)*d)| ≤ |p-1/2| + (|a-c|+|b-d|)/2 := by
  have e : p*a+(1-p)*b - ((1/2)*c+(1-1/2)*d) =
      (p-1/2)*(a-b) + ((a-c)+(b-d))/2 := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (within ha hb))
    (div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num))

theorem compare (pick : W → Idx k) (r : Idx k → ℝ) (g : W → ℝ)
    (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1) (hg : ∀ h, 0 ≤ g h ∧ g h ≤ 1) (n : ℕ) (h : W) :
    |value pick r g n h - value pick fair g n h| ≤
      ∑ i, occupancy pick n h i * |r i - 1/2| := by
  induction n generalizing h with
  | zero => simp [value,occupancy]
  | succ n ih =>
    have a := value_range pick r g hr hg n (h ++ [true])
    have b := value_range pick r g hr hg n (h ++ [false])
    rw [value,value]
    refine (half_control a b).trans ?_
    simp only [occupancy, add_mul, div_mul_eq_mul_div, sum_add_distrib, ← sum_div,
      ite_mul, one_mul,zero_mul, sum_ite_eq, mem_univ, ite_true]
    linarith [ih (h ++ [true]),ih (h ++ [false])]

def trim (a : ℝ) := max 0 (min 1 a)

theorem trim_range (a : ℝ) : 0 ≤ trim a ∧ trim a ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem trim_close (x : ℝ) : |trim (1/2 + x) - 1/2| ≤ |x| := by
  unfold trim
  rcases min_choice (1:ℝ) (1/2+x) with a|a
  · rw [a, max_eq_right zero_le_one]
    have h := a.ge.trans (min_le_right _ _)
    exact (abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1-1/2)).le.trans
      (by linarith [le_abs_self x])
  · rw [a]
    rcases le_total 0 (1/2+x) with b|b
    · rw [max_eq_right b, add_sub_cancel_left]
    · rw [max_eq_left b, zero_sub, abs_neg, abs_of_pos (by norm_num : (0:ℝ)<1/2)]
      linarith [neg_le_abs x]

def adjust (a b x y visits : ℝ) : ℝ :=
  trim (1/2 + ((a+b)/max (a+b) visits) * (given a b x y - given a b a b))

theorem adjust_le {a b x y visits : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y) (hv : 0 ≤ visits) :
    visits * |adjust a b x y visits - 1/2| ≤ |x-a| + |y-b| := by
  have hn := add_nonneg ha hb
  rcases eq_or_lt_of_le hn with h0|h0
  · simp only [adjust, ← h0, zero_div, zero_mul, add_zero]
    norm_num [trim]
    positivity
  have hm : 0 < max (a+b) visits := h0.trans_le (le_max_left _ _)
  unfold adjust
  refine (mul_le_mul_of_nonneg_left (trim_close _) hv).trans ?_
  rw [abs_mul, abs_of_pos (div_pos h0 hm), abs_sub_comm (given a b x y)]
  refine (mul_le_mul (le_max_right (a+b) visits)
    (mul_le_mul_of_nonneg_left (drop_cost ha hb hx hy) (div_pos h0 hm).le)
    (mul_nonneg (div_pos h0 hm).le (abs_nonneg _)) hm.le).trans ?_
  exact le_of_eq (by field_simp)

theorem adjust_exact {a x y visits : ℝ} (ha : 0 < a)
    (hv : visits ≤ a+a) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    adjust a a x y visits = chance x y := by
  have h := add_pos ha ha
  have b : chance a a = 1/2 := by unfold chance; field_simp; ring
  have w := chance_range hx hy
  simp only [adjust, max_eq_left hv, div_self h.ne', given, ite_eq_right h.ne',
    b, one_mul, add_sub_cancel]
  unfold trim
  rw [min_eq_right w.2,max_eq_right w.1]

variable {X : Type} (μ : PMF X)

theorem avg_integrable {g : X → ℝ} {C : ℝ} (hg : ∀ x, 0 ≤ g x ∧ g x ≤ C) :
    Integrable μ g :=
  PMF.summable_toReal_mul_of_abs_le _ _ (C := C) fun x _ ↦ by
    rw [abs_of_nonneg (hg x).1]
    exact (hg x).2

theorem avg_close (x y : X → ℝ) (hx : ∀ a, 0 ≤ x a ∧ x a ≤ 1)
    (hy : ∀ a, 0 ≤ y a ∧ y a ≤ 1) (f : Idx k → X → ℝ)
    (hf : ∀ i, Integrable μ (f i)) (h : ∀ a, |x a - y a| ≤ ∑ i, f i a) :
    |avg μ x - avg μ y| ≤ ∑ i, avg μ (f i) := by
  have p (s : Finset (Idx k)) :
      HasSum (fun a ↦ (μ a).toReal * ∑ i ∈ s, f i a) (∑ i ∈ s, avg μ (f i)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      simp only [sum_insert hi, mul_add]
      exact (hf i).hasSum.add ih
  have w := PMF.abs_tsum_toReal_mul_le μ (f := fun a ↦ x a - y a)
    (C := 1) (fun a _ ↦ within (hx a) (hy a))
  simp only [mul_sub, (avg_integrable μ hx).tsum_sub (avg_integrable μ hy)] at w
  refine w.trans ?_
  rw [← (p univ).tsum_eq]
  exact PMF.tsum_toReal_mul_mono_support _ (avg_integrable μ
    (fun a ↦ ⟨abs_nonneg _,within (hx a) (hy a)⟩)) (p univ).summable (fun a _ ↦ h a)

def visits (pick : X → W → Idx k) (n : ℕ) (i : Idx k) :=
  avg μ fun x ↦ occupancy (pick x) n [] i

def profit (pick : X → W → Idx k) (g : X → W → ℝ) (n : ℕ) (r : Idx k → ℝ) :=
  avg μ fun x ↦ value (pick x) r (g x) n []

theorem profit_range (pick : X → W → Idx k) (g : X → W → ℝ) (n : ℕ)
    {r : Idx k → ℝ} (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1)
    (hg : ∀ x w, 0 ≤ g x w ∧ g x w ≤ 1) :
    0 ≤ profit μ pick g n r ∧ profit μ pick g n r ≤ 1 := by
  have u (x : X) := value_range (pick x) r (g x) hr (hg x) n []
  exact ⟨avg_nonneg _ fun x ↦ (u x).1,
    PMF.tsum_toReal_mul_le_of_support _ (avg_integrable μ u) fun x _ ↦ (u x).2⟩

theorem compare_avg (pick : X → W → Idx k) (g : X → W → ℝ) (n : ℕ)
    {r : Idx k → ℝ} (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1)
    (hg : ∀ x w, 0 ≤ g x w ∧ g x w ≤ 1) :
    |profit μ pick g n r - profit μ pick g n fair| ≤
      ∑ i, visits μ pick n i * |r i - 1/2| := by
  have hu : ∀ i : Idx k, 0 ≤ fair i ∧ fair i ≤ 1 := fun _ ↦ by norm_num [fair]
  have h := avg_close μ _ _
    (fun x ↦ value_range (pick x) r (g x) hr (hg x) n [])
    (fun x ↦ value_range (pick x) fair (g x) hu (hg x) n [])
    (fun i x ↦ occupancy (pick x) n [] i * |r i - 1/2|)
    (fun i ↦ by
      unfold Integrable
      simp only [← mul_assoc]
      exact (avg_integrable μ (fun x ↦ occupancy_range (pick x) n [] i)).mul_right _)
    (fun x ↦ compare (pick x) r (g x) hr (hg x) n [])
  simp only [avg, ← mul_assoc, tsum_mul_right] at h
  exact h

variable (s : Sample) (yes no : Menu)

def tilt (pick : X → W → Idx k) (p : ℕ × W) (n : ℕ) (i : Idx k) :=
  adjust (answer s yes k p false i) (answer s no k p false i)
    (answer s yes k p true i) (answer s no k p true i) (visits μ pick n i)

theorem tilt_range (pick : X → W → Idx k) (p : ℕ × W) (n : ℕ) (i : Idx k) :
    0 ≤ tilt μ s yes no pick p n i ∧ tilt μ s yes no pick p n i ≤ 1 := trim_range _

theorem tilted_control (pick : X → W → Idx k) (g : X → W → ℝ) (p : ℕ × W) (n : ℕ)
    (hg : ∀ x w, 0 ≤ g x w ∧ g x w ≤ 1) :
    |profit μ pick g n (tilt μ s yes no pick p n) - profit μ pick g n fair| ≤
      (k+1:ℝ) * (width s yes k p + width s no k p) := by
  have h (i : Idx k) : visits μ pick n i * |tilt μ s yes no pick p n i - 1/2| ≤
      width s yes k p + width s no k p := by
    exact (adjust_le (valid_mass _ _).1 (valid_mass _ _).1 (valid_mass _ _).1
      (valid_mass _ _).1 (avg_nonneg μ fun x ↦ (occupancy_range (pick x) n [] i).1)).trans
      (add_le_add (width_max _ _ _ _ _) (width_max _ _ _ _ _))
  refine (compare_avg μ pick g n (tilt_range _ _ _ _ _ _ _) hg).trans ?_
  simpa only [sum_const, card_univ, Idx, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_succ] using sum_le_sum (s := univ) (fun i _ ↦ h i)

theorem fair_head (b : Bool) : (ProbComp.eval (ProbComp.uniform Bool) b).toReal = 1/2 := by
  rw [ProbComp.eval_uniform, PMF.uniformOfFintype_apply_toReal]
  norm_num

theorem fair_sample (pick : W → Idx k) (g : W → ProbComp Bool) (n : ℕ) (h : W) :
    value pick fair (fun y ↦ success (g y)) n h =
      success (BitString.sampleList n >>= fun y ↦ g (h ++ y)) := by
  induction n generalizing h with
  | zero => simp [value, BitString.sampleList]
  | succ n ih =>
    rw [value, ih, ih]
    unfold success
    simp only [BitString.sampleList, ProbComp.eval_bind, PMF.bind_bind,
      ProbComp.eval_pure, PMF.pure_bind, List.append_assoc, List.singleton_append]
    conv_rhs => rw [PMF.bind_apply_toReal_tsum, tsum_bool, fair_head, fair_head]
    unfold fair
    ring

end JointRows.Trained.Branches
