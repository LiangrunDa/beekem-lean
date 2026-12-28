import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Cast.Order.Basic

namespace BeeKEM.LabelTrace

variable {G : Type*} (jump : ℕ → G → Bool)

def count (g : ℕ → G) : ℕ → ℕ
  | 0 => 0
  | t+1 => count g t + (if jump t (g t) then 1 else 0)

private theorem count_mono (g : ℕ → G) : Monotone (count jump g) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [count]
  exact Nat.le_add_right _ _

private theorem unique_jump {g : ℕ → G} {t s : ℕ}
    (ht : jump t (g t) = true) (hs : jump s (g s) = true)
    (h : count jump g t = count jump g s) : t = s := by
  rcases lt_trichotomy t s with hts | he | hst
  · have b := count_mono jump g (Nat.succ_le_of_lt hts)
    simp only [count, ht, ite_true] at b
    omega
  · exact he
  · have b := count_mono jump g (Nat.succ_le_of_lt hst)
    simp only [count, hs, ite_true] at b
    omega

noncomputable def extra (g : ℕ → G) (i : ℕ) : G := by
  classical
  exact if h : ∃ t, jump t (g t) = true ∧ count jump g t = i
    then g (h.choose + 1) else g 0

private theorem extra_at {g : ℕ → G} {t : ℕ} (ht : jump t (g t) = true) :
    extra jump g (count jump g t) = g (t+1) := by
  have h : ∃ s, jump s (g s) = true ∧ count jump g s = count jump g t := ⟨t, ht, rfl⟩
  rw [extra, dite_eq_left h, unique_jump jump h.choose_spec.1 ht h.choose_spec.2]

variable (step : ℕ → G → G)

theorem agree {N m : ℕ} {g f : ℕ → G}
    (hg : ∀ i < N, jump i (g i) = false → g (i+1) = step i (g i))
    (hf : ∀ i < N, jump i (f i) = false → f (i+1) = step i (f i))
    (hb : count jump g N ≤ m)
    (h0 : g 0 = f 0) (hnew : ∀ j < m, extra jump g j = extra jump f j) :
    ∀ t ≤ N, g t = f t ∧ count jump g t = count jump f t := by
  intro t
  induction t with
  | zero => exact fun _ ↦ ⟨h0, rfl⟩
  | succ t ih =>
    intro ht
    obtain ⟨hx, hc⟩ := ih (by omega)
    constructor
    · cases hi : jump t (g t) with
      | false =>
        have hj : jump t (f t) = false := hx ▸ hi
        rw [hg t ht hi, hf t ht hj, hx]
      | true =>
        have hj : jump t (f t) = true := hx ▸ hi
        have hlt : count jump g t < m := by
          have b := (count_mono jump g ht).trans hb
          simp only [count, hi, ite_true] at b
          omega
        rw [← extra_at jump hi, ← extra_at jump hj, hnew _ hlt, hc]
    · rw [count, count, hx, hc]

theorem pattern_bound {Ω : Type*} [Fintype Ω] [Fintype G] {N m : ℕ}
    (g : Ω → ℕ → G) (read : ℕ → G → Bool)
    (hstep : ∀ x i, i < N → jump i (g x i) = false → g x (i+1) = step i (g x i))
    (hcount : ∀ x, count jump (g x) N ≤ m)
    (hsep : Function.Injective (fun x (i : Fin N) ↦ read i (g x i))) :
    Fintype.card Ω ≤ Fintype.card G ^ (m + 1) := by
  let code (x : Ω) : G × (Fin m → G) := (g x 0, fun i ↦ extra jump (g x) i)
  have hc : Function.Injective code := by
    intro x y h
    have h0 : g x 0 = g y 0 := congrArg Prod.fst h
    have he (i : ℕ) (hi : i < m) : extra jump (g x) i = extra jump (g y) i :=
      congrFun (congrArg Prod.snd h) ⟨i, hi⟩
    apply hsep
    funext i
    exact congrArg (read i)
      (agree jump step (hstep x) (hstep y) (hcount x) h0 he i i.isLt.le).1
  have h := Fintype.card_le_of_injective code hc
  simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, pow_succ, mul_comm] using h

end BeeKEM.LabelTrace

#print axioms BeeKEM.LabelTrace.agree
#print axioms BeeKEM.LabelTrace.pattern_bound
