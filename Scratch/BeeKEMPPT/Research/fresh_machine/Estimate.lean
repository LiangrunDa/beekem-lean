module

public import Scratch.BeeKEMPPT.Research.fresh_machine.Empirical

@[expose] public section

noncomputable section

namespace JointRows.Trained.Branches

open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM Finset
open scoped NNReal

def readMean (n : ℕ) (u : W) := (points u / (n:ℝ)+1)/2

theorem sample_length (q : ProbComp Bool) (n : ℕ) (u : W) (hu : u ∈ (shots q n).support) :
    u.length = n := by
  rw [shots, ProbComp.eval_replicate_iid, PMF.mem_support_map_iff] at hu
  obtain ⟨x,_,rfl⟩ := hu
  exact List.length_ofFn

theorem points_le (u : W) : |points u| ≤ u.length := by
  induction u with
  | nil => simp [points]
  | cons b t ih =>
    rw [points,List.length_cons,Nat.cast_succ]
    refine (abs_add_le _ _).trans ?_
    cases b <;> norm_num <;> linarith

theorem read_range (q : ProbComp Bool) {n : ℕ} (hn : 0 < n) (u : W)
    (hu : u ∈ (shots q n).support) : 0 ≤ readMean n u ∧ readMean n u ≤ 1 := by
  have e := points_le u
  rw [sample_length q n u hu] at e
  have h : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have lo : -1 ≤ points u / (n:ℝ) :=
    (le_div_iff₀ h).mpr (by linarith [(abs_le.mp e).1])
  have hi : points u / (n:ℝ) ≤ 1 :=
    (div_le_iff₀ h).mpr (by linarith [(abs_le.mp e).2])
  unfold readMean
  constructor <;> linarith

theorem shot_rate (q : ProbComp Bool) {n : ℕ} (hn : 0 < n) :
    avg (shots q n) (fun u ↦ (readMean n u - success q)^2) =
      (1 - (mean q)^2) / (4*n) := by
  have h : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have e (u : W) : readMean n u - success q =
      (-(n:ℝ)*mean q + points u)/(2*n) := by
    rw [readMean, success, mean]
    field_simp
    ring
  unfold avg
  simp only [e, div_pow, ← mul_div_assoc, tsum_div_const]
  rw [shot_square]
  field_simp
  ring

theorem shot_error (q : ProbComp Bool) {n : ℕ} (hn : 0 < n) :
    avg (shots q n) (fun u ↦ |readMean n u - success q|) ≤ 1/(2 * Real.sqrt n) := by
  have w := PMF.sq_tsum_toReal_mul_le (shots q n)
    (f := fun u ↦ |readMean n u - success q|) (C := 1)
    fun u hu ↦ by rw [abs_abs]; exact within (read_range q hn u hu) (success_range _)
  simp only [sq_abs] at w
  apply le_of_sq_le_sq _ (by positivity)
  refine w.trans ?_
  rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  have t := shot_rate q hn
  unfold avg at t
  rw [t]
  rw [one_pow, show (2:ℝ)^2 = 4 by norm_num]
  exact div_le_div_of_nonneg_right (sub_le_self (1:ℝ) (sq_nonneg (mean q))) (by positivity)

variable {k : ℕ}

def reached (pick : W → Idx k) (i : Idx k) : ℕ → W → ProbComp Bool
  | 0, h => pure (decide (pick h = i))
  | j+1, h => do
    let b ← ProbComp.uniform Bool
    reached pick i j (h ++ [b])

theorem reached_step (pick : W → Idx k) (i : Idx k) (j : ℕ) (h : W) :
    success (reached pick i (j+1) h) =
      (success (reached pick i j (h ++ [true])) +
        success (reached pick i j (h ++ [false]))) / 2 := by
  unfold success
  rw [reached, ProbComp.eval_bind, PMF.bind_apply_toReal_tsum, tsum_bool, fair_head, fair_head]
  ring

theorem occupancy_sum (pick : W → Idx k) (i : Idx k) (n : ℕ) (h : W) :
    occupancy pick n h i = ∑ j ∈ range n, success (reached pick i j h) := by
  induction n generalizing h with
  | zero => simp [occupancy]
  | succ n ih =>
    rw [occupancy, sum_range_succ', ih, ih]
    simp only [reached_step, ← sum_div, sum_add_distrib]
    have e : success (reached pick i 0 h) = if pick h = i then 1 else 0 := by
      by_cases v : pick h = i <;> simp [reached, success, v, PMF.pure_apply]
    rw [e, add_comm]

variable {X : Type}

def slot (g : ProbComp X) (pick : X → W → Idx k) (i : Idx k) (j : ℕ) : ProbComp Bool :=
  g >>= fun x ↦ reached (pick x) i j []

theorem visits_sum (g : ProbComp X) (pick : X → W → Idx k) (i : Idx k) (n : ℕ) :
    visits (ProbComp.eval g) pick n i =
      ∑ j ∈ range n, success (slot g pick i j) := by
  unfold visits avg
  simp only [occupancy_sum, mul_sum]
  have h (j : ℕ) : Integrable (ProbComp.eval g) (fun x ↦ success (reached (pick x) i j [])) :=
    avg_integrable _ fun _ ↦ success_range _
  rw [Summable.tsum_finsetSum (fun j _ ↦ h j)]
  apply sum_congr rfl
  intro j _
  rw [slot, success, ProbComp.eval_bind, PMF.bind_apply_toReal_tsum]
  rfl

theorem visits_error (g : ProbComp X) (pick : X → W → Idx k) (i : Idx k) (n : ℕ)
    (est : ℕ → ℝ) :
    |(∑ j ∈ range n, est j) - visits (ProbComp.eval g) pick n i| ≤
      ∑ j ∈ range n, |est j - success (slot g pick i j)| := by
  rw [visits_sum, ← sum_sub_distrib]
  exact abs_sum_le_sum_abs _ _

end JointRows.Trained.Branches
