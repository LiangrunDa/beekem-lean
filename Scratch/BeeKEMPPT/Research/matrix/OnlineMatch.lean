import Scratch.BeeKEMPPT.Research.matrix.FirstMatch

namespace Proofs.BeeKEM.Security.OnlineSign
open Finset
open scoped BigOperators

structure Requester (σ Y : Type*) where
  stop : σ → Bool
  step : σ → Y → Bool × σ

variable {X Ω Y σ : Type*} (P : Requester σ Y)

def direct (draw : Ω → Y) : (n : ℕ) → σ → (Fin n → Ω) → σ × ℕ
  | 0, s, _ => (s, 0)
  | n+1, s, z =>
    if P.stop s then (s, 0)
    else
      let w := direct draw n (P.step s (draw (z 0))).2 (fun i ↦ z i.succ)
      (w.1, w.2 + 1)

def matched (raw : X → Y × Bool) (k : ℕ) : (n : ℕ) → σ →
    (Fin n → Fin k → X) → Option σ
  | 0, s, _ => some s
  | n+1, s, z =>
    if P.stop s then some s
    else
      (first raw (fun y ↦ (P.step s y).1) k (z 0)).elim none (fun y ↦
        matched raw k n (P.step s y).2 (fun i ↦ z i.succ))

theorem calls_le (draw : Ω → Y) (n : ℕ) (s : σ) (z : Fin n → Ω) :
    (direct P draw n s z).2 ≤ n := by
  induction n generalizing s with
  | zero => simp [direct]
  | succ n ih =>
    rw [direct]
    split
    · exact Nat.zero_le _
    · exact Nat.succ_le_succ (ih _ _)

variable [Fintype X] [Fintype Ω] [Nonempty X] [Nonempty Ω]
    {raw : X → Y × Bool} {draw : Ω → Y}

private theorem one_step (h : Fair raw draw) (k n : ℕ) (s : σ) (f : σ → ℝ)
    (zs : Fin n → Fin k → X) (go : P.stop s = false) :
    (𝔼 z, (matched P raw k (n+1) s (Fin.cons z zs)).elim 0 f) =
      (1 - miss k) * 𝔼 w, (matched P raw k n (P.step s (draw w)).2 zs).elim 0 f := by
  simpa [matched, go] using first_law h (fun y ↦ (P.step s y).1) k
    (fun y ↦ (y.elim none (fun a ↦ matched P raw k n (P.step s a).2 zs)).elim 0 f)

theorem selected_law (h : Fair raw draw) (k n : ℕ) (s : σ) (f : σ → ℝ) :
    (𝔼 z, (matched P raw k n s z).elim 0 f) =
      𝔼 w, (1 - miss k) ^ (direct P draw n s w).2 * f (direct P draw n s w).1 := by
  induction n generalizing s with
  | zero => simp [matched, direct]
  | succ n ih =>
    cases go : P.stop s with
    | true => simp [matched, direct, go]
    | false =>
      rw [split_head, split_head (X := Ω)]
      simp only [one_step P h k n s f _ go, direct, go, Bool.false_eq_true, ↓reduceIte,
        Fin.cons_zero, Fin.cons_succ, pow_succ', mul_assoc]
      rw [← mul_expect, expect_comm]
      conv_rhs => rw [expect_comm]
      simp_rw [ih, mul_expect]

theorem terminal_law (h : Fair raw draw) (k n : ℕ) (s : σ) (f : σ → ℝ) (v : ℝ) :
    (𝔼 z, (matched P raw k n s z).elim v f) =
      𝔼 w, (v + (1 - miss k) ^ (direct P draw n s w).2 * (f (direct P draw n s w).1 - v)) := by
  have hh (r : Option σ) : r.elim v f = v + r.elim 0 (fun a ↦ f a - v) := by
    cases r <;> simp
  simp only [hh, expect_add_distrib, Fintype.expect_const, selected_law P h]

theorem timeout_law (h : Fair raw draw) (k n : ℕ) (s : σ) :
    (𝔼 z, if (matched P raw k n s z).isNone then (1:ℝ) else 0) =
      𝔼 w, (1 - (1 - miss k) ^ (direct P draw n s w).2) := by
  have hh (r : Option σ) : (if r.isNone then (1:ℝ) else 0) = r.elim 1 (fun _ ↦ 0) := by
    cases r <;> simp
  simp only [hh, terminal_law P h, zero_add, mul_neg, mul_one, sub_eq_add_neg]

end Proofs.BeeKEM.Security.OnlineSign
