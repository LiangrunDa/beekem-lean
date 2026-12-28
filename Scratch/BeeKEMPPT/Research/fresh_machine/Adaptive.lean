module

public import Scratch.BeeKEMPPT.Research.fresh_machine.Relative

@[expose] public section

namespace BeeKEM.GateFlow

open Finset Real

noncomputable section

structure Sampling (K J X : Type) where
  weights : ℕ → X → J → K → ℝ
  move : ℕ → X → J → X
  default : ℕ → X → ℝ
  report : X → ℝ
  weights_nn : ∀ i s j k, 0 ≤ weights i s j k
  default_bound : ∀ i s, |default i s| ≤ 1
  report_bound : ∀ s, |report s| ≤ 1

variable {K J X : Type} [Fintype K] [Fintype J]

def evaluate (A : Sampling K J X) (x : K → ℝ) : ℕ → X → ℝ
  | 0, s => A.report s
  | i+1, s => normalized (marksWeight (A.weights i s) x)
      (fun j ↦ evaluate A x i (A.move i s j)) (A.default i s)

theorem eval_unit (A : Sampling K J X) (x : K → ℝ) (nn : ∀ k, 0 ≤ x k)
    (h : ℕ) (s : X) : |evaluate A x h s| ≤ 1 := by
  induction h generalizing s with
  | zero => exact A.report_bound s
  | succ i ih =>
    rw [evaluate]
    exact normalized_bound _ _ _ (fun j ↦ sum_nonneg fun k _ ↦
      mul_nonneg (A.weights_nn i s j k) (nn k)) (fun j ↦ ih _) (A.default_bound _ _)

theorem eval_compare (A : Sampling K J X) {x y : K → ℝ} {q : ℕ}
    (b : Between q x y) (h : ℕ) (s : X) :
    |evaluate A x h s - evaluate A y h s| ≤ h * (2/(q:ℝ)) := by
  induction h generalizing s with
  | zero => simp [evaluate]
  | succ i ih =>
    rw [evaluate,evaluate,Nat.cast_add_one,add_mul,one_mul]
    refine normalized_change (linear_between b (A.weights i s) (A.weights_nn i s))
      (by positivity) _ _ _ (A.default_bound _ _) ?_ ?_
    · exact fun _ ↦ eval_unit _ y (fun k ↦ (b k).1) _ _
    · exact fun _ ↦ ih _

variable {D : Type} [Fintype D] [DecidableEq D]

def slotLaw (index : Path → D) (d : D) (p : Path) : ℝ := if index p = d then 1 else 0

theorem slot_simplex (index : Path → D) (n : ℕ) : Simplex n (slotLaw index) := by
  intro p _
  exact ⟨fun k ↦ by unfold slotLaw; split <;> norm_num, by simp [slotLaw]⟩

theorem pulse_symbol (n : ℕ) (index : Path → D) (a : Path → D → ℝ) (p : Path) :
    pulse n (fun q ↦ a p (index q)) p = tilt n (slotLaw index) a p := by
  have e (u : Path) : conditional n (fun q ↦ a p (index q)) u =
      ∑ k, a p k * conditional n (slotLaw index k) u := by
    have z : (fun q ↦ a p (index q)) =
        (fun q ↦ ∑ k, a p k * slotLaw index k q) := by
      funext q
      simp [slotLaw]
    rw [z]
    unfold conditional
    rw [suffix_total (fun k q ↦ a p k * slotLaw index k q)]
    exact sum_congr rfl fun k _ ↦ suffix_scale _ _ _ _
  rw [pulse,e,e,tilt]
  rw [← sum_sub_distrib,div_eq_mul_inv,sum_mul]
  exact sum_congr rfl fun k _ ↦ by unfold pulse; ring

theorem pulse_close {g f : Potential} {n : ℕ} {p : Path} (hp : p.length < n)
    {d : ℝ} (h : ∀ q : Path, q.length = n → |f q-g q| ≤ d) :
    pulse n f p ≤ pulse n g p + d := by
  have l := conditional_order (f := f) (g := fun q ↦ g q+d)
    (show (true::p).length ≤ n from hp) fun q hq ↦ by linarith [(abs_le.mp (h q hq)).2]
  have r := conditional_order (f := g) (g := fun q ↦ f q+d)
    (show (false::p).length ≤ n from hp) fun q hq ↦ by linarith [(abs_le.mp (h q hq)).1]
  unfold conditional at l r
  rw [suffix_add g (fun _ ↦ d),suffix_const] at l
  rw [suffix_add f (fun _ ↦ d),suffix_const] at r
  unfold pulse conditional
  linarith

end
end BeeKEM.GateFlow
