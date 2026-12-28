module

public import Scratch.BeeKEMPPT.Research.fresh_machine.Estimate

@[expose] public section

noncomputable section

namespace JointRows.Trained.Branches.Campaign

open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM Finset
open scoped NNReal

variable {J X Y : Type} {k n m : ℕ}

section

variable [Fintype Y] (μ : PMF Y)

theorem mean_le {f g : Y → ℝ} (h : ∀ y, f y ≤ g y) : avg μ f ≤ avg μ g := by
  simp only [avg, tsum_fintype]
  exact sum_le_sum fun _ _ ↦ mul_le_mul_of_nonneg_left (h _) ENNReal.toReal_nonneg

theorem mean_add (f g : Y → ℝ) :
    avg μ (fun y ↦ f y + g y) = avg μ f + avg μ g := by
  simp only [avg, tsum_fintype, mul_add,sum_add_distrib]

theorem mean_div (f : Y → ℝ) (c : ℝ) :
    avg μ (fun y ↦ f y / c) = avg μ f / c := by
  simp only [avg,tsum_fintype,← mul_div_assoc,sum_div]

theorem mean_scale (f : Y → ℝ) (c : ℝ) :
    avg μ (fun y ↦ c * f y) = c * avg μ f := by
  simp only [avg,tsum_fintype,mul_sum]
  exact sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

theorem mean_sum [Fintype J] (f : J → Y → ℝ) :
    avg μ (fun y ↦ ∑ i, f i y) = ∑ i, avg μ (f i) := by
  simp only [avg,tsum_fintype,mul_sum]
  exact sum_comm

omit [Fintype Y] in
theorem mean_const (c : ℝ) : avg μ (fun _ ↦ c) = c := by
  simp only [avg,tsum_mul_right,PMF.tsum_toReal,one_mul]

theorem mean_diff (f : Y → ℝ) (c : ℝ) :
    |avg μ f - c| ≤ avg μ (fun y ↦ |f y - c|) := by
  have e : avg μ f - c = ∑ y, (μ y).toReal * (f y - c) := by
    simp only [mul_sub,sum_sub_distrib]
    rw [show (∑ y, (μ y).toReal * c) = c from by
      simpa only [avg,tsum_fintype] using mean_const μ c]
    simp only [avg,tsum_fintype]
  rw [e]
  simpa only [avg,tsum_fintype,abs_mul, abs_of_nonneg ENNReal.toReal_nonneg] using
    abs_sum_le_sum_abs (fun y ↦ (μ y).toReal * (f y - c)) univ

end

abbrev Outcomes (J : Type) (m : ℕ) := J → Fin m → Bool

def samples [Fintype J] (f : J → ProbComp Bool) (m : ℕ) : PMF (Outcomes J m) :=
  PMF.pi (fun j ↦ PMF.iid (ProbComp.eval (f j)) m)

def estimate (v : Fin m → Bool) : ℝ≥0 := (readMean m (List.ofFn v)).toNNReal

theorem estimate_bound [Fintype J] (f : J → ProbComp Bool) (j : J) (hm : 0 < m) :
    avg (samples f m) (fun t ↦ |(estimate (t j) : ℝ) - success (f j)|) ≤ 1/(2*Real.sqrt m) := by
  classical
  have h : (samples f m).map (fun t ↦ List.ofFn (t j)) = shots (f j) m := by
    rw [shots, ProbComp.eval_replicate_iid]
    have e := PMF.pi_map_eval (fun i : J ↦ PMF.iid (ProbComp.eval (f i)) m) j
    rw [← e, PMF.map_comp]
    rfl
  have u := shot_error (f j) hm
  unfold avg at u
  rw [← h, PMF.tsum_map_toReal_mul _ (Set.toFinite _)] at u
  refine (mean_le (samples f m) (f := fun t ↦ |(estimate (t j):ℝ) - success (f j)|)
    (g := fun t ↦ |readMean m (List.ofFn (t j)) - success (f j)|) ?_).trans u
  intro t
  rw [estimate,Real.coe_toNNReal]
  have p := points_le (List.ofFn (t j))
  rw [List.length_ofFn] at p
  have a : -1 ≤ points (List.ofFn (t j)) / (m:ℝ) :=
    (le_div_iff₀ (Nat.cast_pos.mpr hm)).mpr (by linarith [(abs_le.mp p).1])
  rw [readMean]
  linarith

abbrev Job (k n : ℕ) := Idx k × ((Bool × Bool) ⊕ Fin n)
abbrev Sheet (k n m : ℕ) := Outcomes (Job k n) m

def measures (t : Sheet k n m) (i : Idx k) : Measure where
  a := estimate (t (i, .inl (false,true)))
  b := estimate (t (i, .inl (false,false)))
  x := estimate (t (i, .inl (true,true)))
  y := estimate (t (i, .inl (true,false)))
  visits := ∑ j, estimate (t (i,.inr j))

variable (g : ProbComp X) (pick : X → W → Idx k) (s : Sample) (yes no : Menu) (p : ℕ × W)

def trialList (n : ℕ) (j : Job k n) : ProbComp Bool :=
  match j.2 with
  | .inl (side,answer) => respondent s (if answer then yes else no) k p side j.1
  | .inr a => slot g pick j.1 a.val

def data (n m : ℕ) : PMF (Sheet k n m) :=
  samples (trialList g pick s yes no p n) m

theorem estimate_visits (i : Idx k) (n : ℕ) (hm : 0 < m) :
    avg (data g pick s yes no p n m) (fun t ↦
      |((measures t i).visits:ℝ) - visits (ProbComp.eval g) pick n i|) ≤
       n * (1/(2*Real.sqrt m)) := by
  let a := data g pick s yes no p n m
  let h := fun j : Fin n ↦ fun t : Sheet k n m ↦
    |(estimate (t (i,.inr j)):ℝ) - success (slot g pick i j.val)|
  have le (t : Sheet k n m) :
      |((measures t i).visits:ℝ) - visits (ProbComp.eval g) pick n i| ≤ ∑ j, h j t := by
    rw [visits_sum, ← Fin.sum_univ_eq_sum_range]
    simp only [measures, NNReal.coe_sum, ← sum_sub_distrib]
    exact abs_sum_le_sum_abs _ _
  have u (j : Fin n) : avg a (h j) ≤ 1/(2*Real.sqrt m) :=
    estimate_bound (trialList g pick s yes no p n) (i,.inr j) hm
  refine (mean_le a le).trans ?_
  rw [mean_sum]
  exact (sum_le_sum (s := univ) (fun j _ ↦ u j)).trans (by simp)

theorem estimate_loss (i : Idx k) (n : ℕ) (hm : 0 < m) :
    avg (data g pick s yes no p n m) (fun t ↦
      (measures t i).loss (answer s yes k p false i) (answer s no k p false i)
        (answer s yes k p true i) (answer s no k p true i) (visits (ProbComp.eval g) pick n i))
        ≤ (4 + n/2 : ℝ) * (1/(2*Real.sqrt m)) := by
  let a := data g pick s yes no p n m
  have u (b c : Bool) : avg a (fun t ↦ |(estimate (t (i,.inl (b,c))):ℝ) -
      answer s (if c then yes else no) k p b i|) ≤ 1/(2*Real.sqrt m) :=
    estimate_bound (trialList g pick s yes no p n) (i,.inl (b,c)) hm
  have e := estimate_visits g pick s yes no p i n hm
  simp only [measures,Measure.loss,mean_add,mean_div]

  have u₁ := u false true
  have u₂ := u false false
  have u₃ := u true true
  have u₄ := u true false
  simp only [measures, a, Bool.false_eq_true, ite_false, ite_true] at e u₁ u₂ u₃ u₄
  linarith

def tolerance (k n m : ℕ) : ℝ := (k + 1 : ℝ) * ((4 + n/2 : ℝ) * (1/(2*Real.sqrt m)))

theorem estimate_error (n : ℕ) (hm : 0 < m) :
    avg (data g pick s yes no p n m)
      (fun t ↦ measureError (ProbComp.eval g) s yes no pick p n (measures t)) ≤
        tolerance k n m := by
  let a := data g pick s yes no p n m
  let f := fun i ↦ fun t : Sheet k n m ↦
    (measures t i).loss (answer s yes k p false i) (answer s no k p false i)
      (answer s yes k p true i) (answer s no k p true i) (visits (ProbComp.eval g) pick n i)
  refine (mean_le a (g := fun t ↦ ∑ i, f i t) (fun _ ↦ min_le_right _ _)).trans ?_
  rw [mean_sum]
  exact (sum_le_sum (s := univ)
    (fun i _ ↦ estimate_loss g pick s yes no p i n hm)).trans
    (by simp [tolerance,Idx])

theorem tariff_eq (k n m : ℕ) :
    2 * tolerance k n m = (k + 1 : ℝ) * (4 + n/2 : ℝ) / Real.sqrt m := by
  unfold tolerance
  ring

end JointRows.Trained.Branches.Campaign
