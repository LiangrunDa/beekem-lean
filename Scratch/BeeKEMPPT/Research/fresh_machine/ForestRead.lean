module

public import Scratch.BeeKEMPPT.Research.fresh_machine.WireRounding

@[expose] public section

namespace BeeKEM.GateFlow

open Finset Real

noncomputable section

def Follows (p w : Path) : Prop := ∃ q : Path, w = q ++ p

theorem follows_parent {w p : Path} {b : Bool} (h : Follows (b::p) w) : Follows p w := by
  obtain ⟨q,rfl⟩ := h
  exact ⟨q ++ [b], by simp⟩

theorem suffix_follows (f g : Potential) (k : ℕ) (p : Path)
    (h : ∀ w : Path, w.length = p.length+k → Follows p w → f w ≤ g w) :
    suffix f k p ≤ suffix g k p := by
  induction k generalizing p with
  | zero => exact h p rfl ⟨[],rfl⟩
  | succ k ih =>
    have e (b : Bool) : suffix f k (b::p) ≤ suffix g k (b::p) :=
      ih _ fun w hw u ↦ h w (by simp only [List.length_cons] at hw; omega) (follows_parent u)
    rw [suffix,suffix]
    exact div_le_div_of_nonneg_right (add_le_add (e false) (e true)) (by norm_num)

theorem conditional_follows {f g : Potential} {n : ℕ} {p : Path} (hp : p.length ≤ n)
    (h : ∀ w : Path, w.length = n → Follows p w → f w ≤ g w) :
    conditional n f p ≤ conditional n g p :=
  suffix_follows _ _ _ _ fun w hw ↦ h _ (by omega)

theorem pulse_dominated {f g c : Potential} {n : ℕ} {p : Path} (hp : p.length < n)
    (h : ∀ w : Path, w.length = n → Follows p w → |f w - g w| ≤ c w) :
    pulse n f p - pulse n g p ≤ conditional n c p := by
  have l := conditional_follows (f := f) (g := fun w ↦ g w + c w)
    (show (true::p).length ≤ n from hp) fun w hw u ↦ by
      linarith [(abs_le.mp (h w hw (follows_parent u))).2]
  have r := conditional_follows (f := g) (g := fun w ↦ f w + c w)
    (show (false::p).length ≤ n from hp) fun w hw u ↦ by
      linarith [(abs_le.mp (h w hw (follows_parent u))).1]
  unfold conditional at l r
  rw [suffix_add] at l r
  rw [fair_split _ _ _ hp]
  unfold pulse conditional
  linarith

inductive CircuitCost (actual replay c : ℝ) : Prop where
  | bound {V E Ω : Type} [Fintype E] [Fintype Ω]
      (rank : V → ℕ) (src dst : E → V) (μ : Ω → ℝ)
      (g v : Ω → V → Bool) (copy used : Ω → E → Bool) (live : Ω → V → Bool) (y : V)
      (nn : ∀ w, 0 ≤ μ w) (acyclic : ∀ e, rank (src e) < rank (dst e))
      (target : ∀ w, live w y = true)
      (past : ∀ w e, used w e = true → live w (src e) = true)
      (local_ok : ∀ w x, live w x = true →
        (∀ e, dst e = x → used w e = true → copy w e = v w (src e)) → g w x = v w x)
      (out : ∑ w, μ w * signBit (g w y) = actual)
      (ran : ∑ w, μ w * signBit (v w y) = replay)
      (fee : (∑ e, collision μ (fun w ↦ used w e) (fun w ↦ copy w e)
        (fun w ↦ g w (src e))) ≤ c)

theorem cost_bound {actual replay c : ℝ} (h : CircuitCost actual replay c) :
    |actual - replay| ≤ 2*c := by
  cases h with
  | bound rank src dst μ g v copy used live y nn acyclic target past local_ok out ran fee =>
    rw [← out,← ran]
    exact (certified_error rank src dst μ g v copy used live y nn acyclic target past local_ok).trans
      (mul_le_mul_of_nonneg_left fee (by norm_num))

variable {K J X : Type} [Fintype K] [Fintype J]

theorem forest_read [DecidableEq K] (n h : ℕ)
    (x : Path → K → ℝ) (A : ℕ → Path → Sampling K J X) (s : ℕ → Path → X)
    {B q : ℕ} (hq : 0 < q)
    (hi : ∀ w k, x w k ≤ 1) (lo : ∀ w k, x w k = 0 ∨ 1/(2:ℝ)^B ≤ x w k)
    {t ε : ℝ} (ht : 0 ≤ t) (S : Potential) (F C : ℕ → Potential)
    (score : ∀ i < n, Oriented n i S (F i) ε)
    (link : ∀ i < n, ∀ p : Path, p.length = i → ∀ w : Path, w.length = n → Follows p w →
      CircuitCost (F i w) (evaluate (A i p) (x w) h (s i p)) (C i w)) :
    n*t*(ε*levelMean S n) ≤
      Fintype.card K * log ((q:ℝ)*B+2) + n*(t^2/2) + t*(n*(h*(2/(q:ℝ)))) +
        t*(2*∑ i ∈ range n, levelMean (C i) n) := by
  refine (adaptive_read n h x A s hq hi lo ht S F score).trans ?_
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ ht
  rw [mul_sum]
  refine sum_le_sum ?_
  intro i hi'
  have lt := mem_range.mp hi'
  rw [← canonical_prefix n (C i) lt.le, ← level_scale]
  refine level_order _ _ _ ?_
  intro p hp
  have e := pulse_dominated (f := F i)
    (g := fun w ↦ evaluate (A i p) (x w) h (s i p)) (c := fun w ↦ 2*C i w)
    (show p.length < n by omega) (fun w hw u ↦ cost_bound (link i lt p hp w hw u))
  exact e.trans (suffix_scale _ _ _ _).le

end
end BeeKEM.GateFlow
