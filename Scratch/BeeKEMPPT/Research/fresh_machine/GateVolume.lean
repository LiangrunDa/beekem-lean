module

public import Scratch.BeeKEMPPT.Research.fresh_machine.GateFlux

@[expose] public section

namespace BeeKEM.GateFlow

open Finset Real

noncomputable section

variable {n : ℕ} (w : Mass n)

def total (p : Path) := xlog (w.val p)
def branch (p : Path) := cost (w.val (false::p)) (w.val (true::p))

theorem charge {i : ℕ} (hi : i < n) : drop (total w) i = layer (branch w) i := by
  unfold drop
  rw [sub_eq_iff_eq_add,layer, ← layer_add]
  apply layer_eq
  intro p hp
  have k : p.length < n := by omega
  unfold total branch cost
  rw [w.split p k]
  ring

def Reports (g : Gate n) (i : ℕ) : Prop :=
  (∀ p : Path, p.length = i → entropy g p = branch w p) ∧
  (∀ p : Path, p.length = i+1 → entropy g p = 0)

theorem reports_of_mass (g : Gate n) (i : ℕ)
    (a : ∀ p : Path, p.length = i → g.1.val p = w.val (false::p))
    (b : ∀ p : Path, p.length = i → g.2.val p = w.val (true::p))
    (h : ∀ p : Path, p.length = i+1 → g.1.val p = 0 ∨ g.2.val p = 0) :
    Reports w g i := by
  constructor
  · intro p hp
    rw [entropy,a p hp,b p hp,branch]
  · intro p hp
    rcases h p hp with k|k <;> simp [entropy,k]

theorem reports_gain {g : Gate n} {i : ℕ} (hi : i < n) (h : Reports w g i) :
    gain g i = drop (total w) i := by
  rw [gain,drop,charge w hi,layer_eq _ _ _ h.1,
    layer_eq _ (fun _ ↦ 0) _ h.2,layer_zero,sub_zero]

theorem reports_sum (out : ℕ → Gate n) (h : ∀ i, i < n → Reports w (out i) i) :
    ∑ i ∈ range n, gain (out i) i = xlog (w.val []) - layer (total w) n := by
  change _ = total w [] - _
  rw [← sum_drop]
  exact sum_congr rfl fun i hi ↦ reports_gain w (mem_range.mp hi) (h i (mem_range.mp hi))

theorem limit_log {c x y : ℝ} (hc : 0 < c) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ≤ c*y) :
    xlog x ≤ (log c + log y)*x := by
  rcases hx.eq_or_lt with l|l
  · simp [← l]
  have j : 0 < y := by
    rcases hy.eq_or_lt with k|k
    · rw [← k,mul_zero] at h
      linarith
    · exact k
  rw [← log_mul hc.ne' j.ne',mul_comm _ x]
  exact mul_le_mul_of_nonneg_left (log_le_log l h) hx

theorem volume {c : ℝ} (hc : 0 < c)
    (leaf : ∀ p : Path, p.length = n → w.val p ≤ c * w.val [])
    (out : ℕ → Gate n) (h : ∀ i, i < n → Reports w (out i) i) :
    -log c * w.val [] ≤ ∑ i ∈ range n, gain (out i) i := by
  rw [reports_sum w out h]
  have e := layer_le (total w) (fun p ↦ (log c + log (w.val [])) * w.val p) n
    (fun p hp ↦ limit_log hc (w.nn p) (w.nn []) (leaf p hp))
  rw [layer_scale,layer_mass w le_rfl] at e
  unfold xlog
  linarith

theorem coset_volume (r : ℕ)
    (leaf : ∀ p : Path, p.length = n → w.val p ≤ ((2:ℝ)^r / 2^n)*w.val [])
    (out : ℕ → Gate n) (h : ∀ i, i < n → Reports w (out i) i) :
    ((n:ℝ)-r) * log 2 * w.val [] ≤ ∑ i ∈ range n, gain (out i) i := by
  refine le_trans (le_of_eq ?_) (volume w (by positivity) leaf out h)
  rw [log_div (by positivity) (by positivity),log_pow,log_pow]
  ring

end
end BeeKEM.GateFlow
