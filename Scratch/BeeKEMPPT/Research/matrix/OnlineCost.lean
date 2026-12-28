import Scratch.BeeKEMPPT.Research.matrix.OnlineMatch

namespace Proofs.BeeKEM.Security.OnlineSign
open Finset
open scoped BigOperators

theorem drop_nonneg (k c : ℕ) : 0 ≤ 1 - (1 - miss k)^c :=
  sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr (miss_range k).2)
    (sub_le_self 1 (miss_range k).1))

theorem drop_le (k c : ℕ) : 1 - (1 - miss k)^c ≤ (c:ℝ) * miss k := by
  induction c with
  | zero => simp
  | succ c ih =>
    have h := mul_nonneg (drop_nonneg k c) (miss_range k).1
    rw [pow_succ, Nat.cast_succ]
    linarith

variable {X Ω Y σ : Type*} [Fintype X] [Fintype Ω] [Nonempty X] [Nonempty Ω]
    (P : Requester σ Y) {raw : X → Y × Bool} {draw : Ω → Y}

noncomputable def timeout (raw : X → Y × Bool) (k n : ℕ) (s : σ) : ℝ :=
  𝔼 z, if (matched P raw k n s z).isNone then (1:ℝ) else 0

theorem timeout_mean (h : Fair raw draw) (k n : ℕ) (s : σ) :
    timeout P raw k n s ≤ (𝔼 w, ((direct P draw n s w).2 : ℝ)) * miss k := by
  rw [timeout, timeout_law P h, expect_mul]
  exact expect_le_expect fun _ _ ↦ drop_le _ _

theorem timeout_le (h : Fair raw draw) (k n : ℕ) (s : σ) :
    timeout P raw k n s ≤ (n:ℝ) * miss k := by
  refine (timeout_mean P h k n s).trans (mul_le_mul_of_nonneg_right ?_ (miss_range k).1)
  exact expect_le (univ_nonempty) (fun w _ ↦ Nat.cast_le.mpr (calls_le P draw n s w))

theorem charge (h : Fair raw draw) (k n : ℕ) (s : σ) (f : σ → ℝ) {v D : ℝ}
    (hf : ∀ a, |v - f a| ≤ D) :
    |(𝔼 z, (matched P raw k n s z).elim v f) - (𝔼 w, f (direct P draw n s w).1)| ≤
      timeout P raw k n s * D := by
  rw [terminal_law P h, ← expect_sub_distrib, timeout, timeout_law P h, expect_mul]
  refine (abs_expect_le _ _).trans (expect_le_expect fun w _ ↦ ?_)
  have aux (x q : ℝ) : v + q*(x-v) - x = (1-q)*(v-x) := by ring
  rw [aux, abs_mul, abs_of_nonneg (drop_nonneg k _)]
  exact mul_le_mul_of_nonneg_left (hf _) (drop_nonneg k _)

theorem terminal_le (h : Fair raw draw) (k n : ℕ) (s : σ) (f : σ → ℝ) {v : ℝ}
    (hf : ∀ a, |v - f a| ≤ 1) :
    |(𝔼 z, (matched P raw k n s z).elim v f) - (𝔼 w, f (direct P draw n s w).1)| ≤
      (n:ℝ) * (1/2 : ℝ)^k := by
  exact (charge P h k n s f hf).trans ((mul_one _).le.trans (timeout_le P h k n s))

theorem acceptance (h : Fair raw draw) (k n : ℕ) (s : σ) (f : σ → ℝ)
    (hf : ∀ a, 0 ≤ f a ∧ f a ≤ 1) :
    let p := 𝔼 z, (matched P raw k n s z).elim 1 f
    let q := 𝔼 w, f (direct P draw n s w).1
    q ≤ p ∧ p ≤ q + (n:ℝ) * (1/2 : ℝ)^k := by
  dsimp only
  constructor
  · rw [terminal_law P h]
    refine expect_le_expect fun w _ ↦ ?_
    have hu := (hf (direct P draw n s w).1).2
    have hh := mul_nonneg (drop_nonneg k (direct P draw n s w).2) (sub_nonneg.mpr hu)
    linarith
  · have hh (a : σ) : |1 - f a| ≤ 1 := by
      rw [abs_of_nonneg (sub_nonneg.mpr (hf a).2)]
      exact sub_le_self _ (hf a).1
    exact sub_le_iff_le_add'.mp (abs_le.mp (terminal_le P h k n s f hh)).2

end Proofs.BeeKEM.Security.OnlineSign
