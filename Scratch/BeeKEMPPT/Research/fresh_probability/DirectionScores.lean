import Scratch.BeeKEMPPT.Research.fresh_probability.RandomShifts
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

noncomputable section
namespace BeeKEM.Research.FreshProbability.DirectionScores

open Finset RandomShifts
open scoped BigOperators
variable {G X : Type*}

theorem mean_pow_two [Fintype X] [Nonempty X] (f : X → ℝ) (k : ℕ) :
    (𝔼 x, f x) ^ (2^k : ℕ) ≤ 𝔼 x, (f x) ^ (2^k : ℕ) := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    rw [pow_succ' 2 k, pow_mul]
    have sq : (𝔼 x, f x)^2 ≤ 𝔼 x, (f x)^2 := by
      simpa only [mul_one,one_pow,Fintype.expect_const] using
        (expect_mul_sq_le_sq_mul_sq univ f (fun _ => 1))
    refine (pow_le_pow_left₀ (sq_nonneg _) sq _).trans ?_
    simp only [pow_mul]
    exact ih (fun x => f x^2)

variable [AddCommGroup G]

def total (f : G → ℝ) {k : ℕ} (u : Fin k → G) (x : G) : ℝ :=
  ∑ s : Fin k → Bool, f (x + offset u s)

def score (f : G → ℝ) {k : ℕ} (u : Fin k → G) (x : G) : ℝ :=
  𝔼 s : Fin k → Bool, f (x + offset u s)

theorem total_eq (f : G → ℝ) {k : ℕ} (u : Fin k → G) (x : G) :
    total f u x = (2:ℝ)^k * score f u x := by
  rw [total,score,← Fintype.card_mul_expect,card_masks,Nat.cast_pow,Nat.cast_ofNat]

theorem total_zero (f : G → ℝ) (u : Fin 0 → G) (x : G) :
    total f u x = f x := by
  simp [total,offset]

theorem total_cons (f : G → ℝ) {k : ℕ} (u : Fin k → G) (v x : G) :
    total f (Fin.cons v u) x = total f u x + total f u (x+v) := by
  let e := Fin.consEquiv (fun _ : Fin (k+1) => Bool)
  rw [total, ← e.sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [e,total,Fin.consEquiv_apply,offset,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,
    Bool.false_eq_true,↓reduceIte,zero_add,← add_assoc]
  exact add_comm _ _

variable [Fintype G]

def potential (f : G → ℝ) (θ : ℝ) {k : ℕ} (u : Fin k → G) : ℝ :=
  𝔼 x, Real.exp (θ * total f u x)

theorem potential_nonneg (f : G → ℝ) (θ : ℝ) {k : ℕ} (u : Fin k → G) :
    0 ≤ potential f θ u := expect_nonneg fun _ _ => (Real.exp_pos _).le

theorem potential_one {f : G → ℝ} (hf : ∀ x, 0 ≤ f x) {θ : ℝ} (hθ : 0 ≤ θ)
    {k : ℕ} (u : Fin k → G) : 1 ≤ potential f θ u := by
  refine le_expect univ_nonempty fun x _ => Real.one_le_exp_iff.mpr ?_
  exact mul_nonneg hθ (sum_nonneg fun _ _ => hf _)

theorem mean_potential (f : G → ℝ) (θ : ℝ) {k : ℕ} (u : Fin k → G) :
    (𝔼 v, potential f θ (Fin.cons v u)) = (potential f θ u)^2 := by
  unfold potential
  rw [expect_comm,pow_two,expect_mul]
  refine expect_congr rfl fun x _ => ?_
  simp only [total_cons,mul_add,Real.exp_add,← mul_expect]
  let e : G ≃ G := ⟨fun v => x+v, fun y => y-x,
    fun v => add_sub_cancel_left x v,fun y => add_sub_cancel x y⟩
  exact congrArg (Real.exp (θ * total f u x) * ·)
    (Fintype.expect_equiv e _ _ (fun _ => rfl))

theorem dominated (f : G → ℝ) (θ : ℝ) {k : ℕ} (a : (Fin k → G) → ℝ)
    (dom : ∀ u, (a u)^(2^k : ℕ) ≤ potential f θ u) :
    (𝔼 u, a u) ≤ 𝔼 x, Real.exp (θ * f x) := by
  induction k with
  | zero =>
    refine expect_le univ_nonempty fun u _ => ?_
    simpa only [pow_zero,pow_one,potential,total_zero] using dom u
  | succ k ih =>
    rw [mean_cons,expect_comm]
    refine ih _ fun u => ?_
    have h : (𝔼 v, a (Fin.cons v u)) ^ (2^(k+1) : ℕ) ≤ (potential f θ u)^2 := by
      rw [← mean_potential]
      exact (mean_pow_two _ _).trans (expect_le_expect fun v _ => dom _)
    rw [pow_succ 2 k,pow_mul] at h
    exact le_of_sq_le_sq h (potential_nonneg _ _ _)

def cost (G : Type*) [Fintype G] (k : ℕ) := Real.log (Fintype.card G) / (2:ℝ)^k

theorem point_le (f : G → ℝ) (θ : ℝ) {k : ℕ} (u : Fin k → G) (x : G) :
    (Real.exp (θ * score f u x - cost G k))^(2^k : ℕ) ≤ potential f θ u := by
  have pos : (0:ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have eq : (2:ℝ)^k * (θ * score f u x - cost G k) =
      θ * total f u x - Real.log (Fintype.card G) := by
    rw [total_eq,cost,mul_sub,mul_div_cancel₀ _ (by positivity)]
    ring
  rw [← Real.exp_natCast_mul,Nat.cast_pow,Nat.cast_ofNat,eq,Real.exp_sub,Real.exp_log pos,
    div_le_iff₀ pos,mul_comm (potential f θ u),potential,Fintype.card_mul_expect]
  exact single_le_sum (f := fun y => Real.exp (θ * total f u y))
    (fun _ _ => (Real.exp_pos _).le) (mem_univ x)

def peak (f : G → ℝ) {k : ℕ} (u : Fin k → G) : ℝ :=
  univ.sup' univ_nonempty (score f u)

theorem exponential (f : G → ℝ) (θ : ℝ) (k : ℕ) :
    (𝔼 u : Fin k → G, Real.exp (θ * peak f u - cost G k)) ≤
      𝔼 x, Real.exp (θ * f x) := by
  refine dominated f θ _ fun u => ?_
  obtain ⟨x,_,hx⟩ := exists_mem_eq_sup' univ_nonempty (score f u)
  rw [peak,hx]
  exact point_le f θ u x

def loss (f : G → ℝ) (k : ℕ) (α : ℝ) : Set (Fin k → G) :=
  {u | ∃ x, α ≤ score f u x}

theorem loss_moment {f : G → ℝ} (hf : ∀ x, 0 ≤ f x) {θ : ℝ} (hθ : 0 ≤ θ)
    (k : ℕ) (α : ℝ) :
    1 + (Real.exp (θ * α - cost G k) - 1) * density (loss f k α) ≤
      𝔼 x, Real.exp (θ * f x) := by
  let a := fun u : Fin k → G => 1 + (Real.exp (θ * α - cost G k) - 1) * flag (u ∈ loss f k α)
  have bound (u : Fin k → G) : (a u)^(2^k : ℕ) ≤ potential f θ u := by
    by_cases hu : u ∈ loss f k α
    · dsimp only [a]
      rw [flag_yes hu, mul_one,add_sub_cancel]
      obtain ⟨x,hx⟩ := hu
      refine le_trans ?_ (point_le f θ u x)
      exact pow_le_pow_left₀ (Real.exp_pos _).le
        (Real.exp_le_exp.mpr (sub_le_sub (mul_le_mul_of_nonneg_left hx hθ) le_rfl)) _
    · simp only [a,flag_no hu, mul_zero,add_zero,one_pow]
      exact potential_one hf hθ u
  simpa only [a,expect_add_distrib,Fintype.expect_const,← mul_expect,density] using
    dominated f θ a bound

theorem mgf_le {f : G → ℝ} (hf : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1) (θ : ℝ) :
    (𝔼 x, Real.exp (θ * f x)) ≤ 1 + (Real.exp θ - 1) * (𝔼 x, f x) := by
  calc
    _ ≤ 𝔼 x, (1 + (Real.exp θ - 1) * f x) := by
      refine expect_le_expect fun x _ => ?_
      have h := convexOn_exp.2 (Set.mem_univ θ) (Set.mem_univ 0)
        (hf x) (sub_nonneg.mpr (h1 x)) (by ring)
      simp only [smul_eq_mul,mul_zero,add_zero,Real.exp_zero] at h
      rw [mul_comm θ]
      exact h.trans_eq (by ring)
    _ = _ := by rw [expect_add_distrib,Fintype.expect_const,← mul_expect]

theorem loss_le_mgf {f : G → ℝ} (hf : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1)
    {θ : ℝ} (hθ : 0 ≤ θ) (k : ℕ) (α : ℝ) :
    (Real.exp (θ * α - cost G k) - 1) * density (loss f k α) ≤
      (Real.exp θ - 1) * (𝔼 x, f x) :=
  le_of_add_le_add_left ((loss_moment hf hθ k α).trans (mgf_le hf h1 θ))

theorem log_two : (2:ℝ)/3 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]

omit [AddCommGroup G] in
theorem cost_bound {k n : ℕ} {α : ℝ}
    (size : Fintype.card G ≤ 2^n) (pos : 0 < Fintype.card G)
    (width : 2 * (n:ℝ) ≤ α * (2:ℝ)^k) :
    cost G k ≤ Real.log 2 * α / 2 := by
  rw [cost,div_le_iff₀ (by positivity)]
  have lc : Real.log (Fintype.card G) ≤ Real.log ((2:ℝ)^n) :=
    Real.log_le_log (Nat.cast_pos.mpr pos) (by exact_mod_cast size)
  rw [Real.log_pow] at lc
  refine lc.trans ?_
  have enough := mul_le_mul_of_nonneg_left width (by linarith [log_two] : 0 ≤ Real.log 2)
  linarith

theorem simultaneous {f : G → ℝ} (hf : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1)
    {k n : ℕ} {α : ℝ} (ha : 0 < α)
    (size : Fintype.card G ≤ 2^n) (width : 2 * (n:ℝ) ≤ α * (2:ℝ)^k) :
    density {u : Fin k → G | ∃ x, α ≤ score f u x} ≤ 3 * (𝔼 x, f x) / α := by
  have m := loss_le_mgf hf h1 (by linarith [log_two] : 0 ≤ Real.log 2) k α
  rw [Real.exp_log (by norm_num : (0:ℝ)<2),show (2:ℝ)-1=1 by norm_num,one_mul] at m
  have d : α/3 ≤ Real.exp (Real.log 2 * α - cost G k) - 1 := by
    have e := Real.add_one_le_exp (Real.log 2 * α - cost G k)
    have c := cost_bound size Fintype.card_pos width
    have l := mul_le_mul_of_nonneg_right log_two ha.le
    linarith
  have h := (mul_le_mul_of_nonneg_right d (density_nonneg (loss f k α))).trans m
  change density (loss f k α) ≤ _
  rw [le_div_iff₀ ha]
  linarith

theorem requested {f : G → ℝ} (hf : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1)
    {k n : ℕ} {α : ℝ} (ha : 0 < α)
    (size : Fintype.card G ≤ 2^n) (width : 2 * (n:ℝ) / α ≤ (2:ℝ)^k) :
    density {u : Fin k → G | ∃ x, α ≤ score f u x} ≤ 4 * (𝔼 x, f x) / α := by
  rw [div_le_iff₀ ha,mul_comm _ α] at width
  refine (simultaneous hf h1 ha size width).trans (div_le_div_of_nonneg_right ?_ ha.le)
  exact mul_le_mul_of_nonneg_right (by norm_num) (expect_nonneg fun x _ => hf x)

theorem exp_expect [Fintype X] [Nonempty X] (g : X → ℝ) :
    Real.exp (𝔼 i, g i) ≤ 𝔼 i, Real.exp (g i) := by
  have h : (𝔼 i, (g i - (𝔼 j, g j) + 1)) ≤
      𝔼 i, Real.exp (g i - 𝔼 j, g j) :=
    expect_le_expect fun _ _ => Real.add_one_le_exp _
  simp only [expect_add_distrib,expect_sub_distrib,Fintype.expect_const,sub_self,zero_add,
    Real.exp_sub, ← expect_div] at h
  exact (one_le_div (Real.exp_pos _)).mp h

theorem mean_peak (f : G → ℝ) {θ : ℝ} (hθ : 0 < θ) (k : ℕ) :
    (𝔼 u : Fin k → G, peak f u) ≤
      (cost G k + Real.log (𝔼 x, Real.exp (θ * f x))) / θ := by
  have h := (exp_expect _).trans (exponential f θ k)
  rw [expect_sub_distrib,Fintype.expect_const,← mul_expect] at h
  have hp := (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le h)).mpr h
  rw [le_div_iff₀ hθ]
  linarith

theorem mean_peak_linear {f : G → ℝ} (hf : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1)
    {n : ℕ} (size : Fintype.card G ≤ 2^n) (k : ℕ) :
    (𝔼 u : Fin k → G, peak f u) ≤ (n:ℝ)/2^k + (3/2:ℝ)*(𝔼 x, f x) := by
  have h := (exp_expect _).trans ((exponential f (Real.log 2) k).trans
    (mgf_le hf h1 (Real.log 2)))
  rw [expect_sub_distrib,Fintype.expect_const,← mul_expect,Real.exp_log (by norm_num : (0:ℝ)<2),
    show (2:ℝ)-1=1 by norm_num,one_mul] at h
  have m := (Real.add_one_le_exp _).trans h
  have lc : Real.log (Fintype.card G) ≤ Real.log ((2:ℝ)^n) :=
    Real.log_le_log (Nat.cast_pos.mpr Fintype.card_pos) (by exact_mod_cast size)
  rw [Real.log_pow] at lc
  have c : cost G k ≤ (n:ℝ)/2^k * Real.log 2 := by
    rw [cost,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right lc (by positivity)
  have e := mul_le_mul_of_nonneg_right log_two (expect_nonneg (s := univ) (fun x _ => hf x))
  apply le_of_mul_le_mul_left _ (by linarith [log_two] : 0 < Real.log 2)
  linarith

def restricted (f : G → ℝ) {k : ℕ} (u : Fin k → G) (x : G) (w : (Fin k → Bool) → ℝ) :=
  (𝔼 s, w s * f (x + offset u s)) / 𝔼 s, w s

def filtered_loss (f : G → ℝ) (k : ℕ) (α δ : ℝ) : Set (Fin k → G) :=
  {u | ∃ x, ∃ w : (Fin k → Bool) → ℝ,
    (∀ s, 0 ≤ w s ∧ w s ≤ 1) ∧ δ ≤ (𝔼 s, w s) ∧ α/δ ≤ restricted f u x w}

theorem filtered {f : G → ℝ} (hf : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1)
    {k n : ℕ} {α δ : ℝ} (ha : 0 < α) (hd : 0 < δ)
    (size : Fintype.card G ≤ 2^n) (width : 2 * (n:ℝ) ≤ α * (2:ℝ)^k) :
    density (filtered_loss f k α δ) ≤ 3 * (𝔼 x, f x) / α := by
  refine le_trans (density_mono ?_) (simultaneous hf h1 ha size width)
  rintro u ⟨x,w,hw,mass,large⟩
  refine ⟨x,?_⟩
  have pos := hd.trans_le mass
  have e := (le_div_iff₀ pos).mp large
  calc
    α = α/δ * δ := (div_mul_cancel₀ _ hd.ne').symm
    _ ≤ α/δ * (𝔼 s, w s) := mul_le_mul_of_nonneg_left mass (div_nonneg ha.le hd.le)
    _ ≤ 𝔼 s, w s * f (x + offset u s) := e
    _ ≤ score f u x := expect_le_expect fun s _ =>
      mul_le_of_le_one_left (hf _) (hw s).2

theorem filtered_average [Fintype X] {f : X → G → ℝ} (hf : ∀ a x, 0 ≤ f a x)
    (h1 : ∀ a x, f a x ≤ 1) {k n : ℕ} {α δ : ℝ} (ha : 0 < α) (hd : 0 < δ)
    (size : Fintype.card G ≤ 2^n) (width : 2 * (n:ℝ) ≤ α * (2:ℝ)^k) :
    (𝔼 a, density (filtered_loss (f a) k α δ)) ≤ 3 * (𝔼 a, 𝔼 x, f a x) / α := by
  rw [mul_expect,expect_div]
  exact expect_le_expect fun a _ => filtered (hf a) (h1 a) ha hd size width

theorem score_le_peak (f : G → ℝ) {k : ℕ} (u : Fin k → G) (x : G) :
    score f u x ≤ peak f u := le_sup' (score f u) (mem_univ x)

theorem restricted_le {f : G → ℝ} (hf : ∀ x, 0 ≤ f x)
    {k : ℕ} {δ : ℝ} (hd : 0 < δ) (u : Fin k → G) (x : G)
    (w : (Fin k → Bool) → ℝ) (hw : ∀ s, 0 ≤ w s ∧ w s ≤ 1) (mass : δ ≤ 𝔼 s, w s) :
    restricted f u x w ≤ peak f u / δ := by
  have lower : 0 ≤ score f u x := expect_nonneg fun _ _ => hf _
  have upper := score_le_peak f u x
  refine le_trans (div_le_div_of_nonneg_right ?_ (hd.le.trans mass))
    (div_le_div_of_nonneg_left (lower.trans upper) hd mass)
  refine le_trans ?_ upper
  exact expect_le_expect fun s _ => mul_le_of_le_one_left (hf _) (hw s).2

theorem adaptive_mean [Fintype X] [Nonempty X] {f : X → G → ℝ}
    (hf : ∀ a x, 0 ≤ f a x) (h1 : ∀ a x, f a x ≤ 1)
    {k n : ℕ} {δ : ℝ} (hd : 0 < δ) (size : Fintype.card G ≤ 2^n)
    (x : X → (Fin k → G) → G) (w : X → (Fin k → G) → (Fin k → Bool) → ℝ)
    (hw : ∀ a u s, 0 ≤ w a u s ∧ w a u s ≤ 1) (mass : ∀ a u, δ ≤ 𝔼 s, w a u s) :
    (𝔼 a, 𝔼 u, restricted (f a) u (x a u) (w a u)) ≤
      ((n:ℝ)/2^k + (3/2:ℝ)*(𝔼 a, 𝔼 y, f a y)) / δ := by
  calc
    _ ≤ 𝔼 a, 𝔼 u : Fin k → G, peak (f a) u / δ :=
      expect_le_expect fun a _ => expect_le_expect fun u _ =>
        restricted_le (hf a) hd u _ _ (hw a u) (mass a u)
    _ ≤ 𝔼 a, ((n:ℝ)/2^k + (3/2:ℝ)*(𝔼 y, f a y)) / δ := by
      refine expect_le_expect fun a _ => ?_
      rw [← expect_div]
      exact div_le_div_of_nonneg_right (mean_peak_linear (hf a) (h1 a) size k) hd.le
    _ = _ := by rw [← expect_div,expect_add_distrib,Fintype.expect_const,← mul_expect]

#print axioms exponential
#print axioms loss_le_mgf
#print axioms simultaneous
#print axioms requested
#print axioms mean_peak
#print axioms mean_peak_linear
#print axioms filtered_average
#print axioms adaptive_mean
end BeeKEM.Research.FreshProbability.DirectionScores
end
