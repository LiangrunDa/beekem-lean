module

public import Scratch.BeeKEMPPT.Research.fresh_machine.GateVolume

@[expose] public section

namespace BeeKEM.GateFlow

open Finset Real

noncomputable section

theorem count_code {x y a b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ax : a = 0 → x = 0) (by' : b = 0 → y = 0) :
    cost x y ≤ (x+y)*log (a+b) - (x*log a + y*log b) := by
  rcases ha.eq_or_lt with p|p
  · simp [← p,ax p.symm]
  rcases hb.eq_or_lt with q|q
  · simp [← q,by' q.symm]
  have k := add_pos p q
  have h := major hx hy (div_pos p k) (div_pos q k) (by rw [← add_div,div_self k.ne'])
  rw [log_div p.ne' k.ne', log_div q.ne' k.ne'] at h
  linarith

theorem layer_sub (f g : Potential) (i : ℕ) :
    layer (fun p ↦ f p - g p) i = layer f i - layer g i := by
  rw [eq_sub_iff_add_eq, ← layer_add]
  apply layer_eq
  intro p _
  rw [sub_add_cancel]

variable {n : ℕ} {S : Type} [Fintype S]

structure Counts (w : Mass n) (S : Type) [Fintype S] where
  no : S → ℝ
  yes : S → ℝ
  left : Path → S → ℝ
  right : Path → S → ℝ
  cno : ∀ j, 0 ≤ no j
  cyes : ∀ j, 0 ≤ yes j
  lnn : ∀ p j, 0 ≤ left p j
  rnn : ∀ p j, 0 ≤ right p j
  impossibleL : ∀ p j, no j = 0 → left p j = 0
  impossibleR : ∀ p j, yes j = 0 → right p j = 0
  lmass : ∀ p : Path, p.length < n → ∑ j, left p j = w.val (false::p)
  rmass : ∀ p : Path, p.length < n → ∑ j, right p j = w.val (true::p)

variable {w : Mass n} (C : Counts w S)

def before (p : Path) :=
  ∑ j, (C.left p j + C.right p j) * log (C.no j + C.yes j)

def after (p : Path) :=
  ∑ j, (C.left p j * log (C.no j) + C.right p j * log (C.yes j))

def uncertainty (p : Path) := ∑ j, cost (C.left p j) (C.right p j)

def observed (i : ℕ) := layer (branch w) i - layer (uncertainty C) i

theorem count_local (p : Path) : uncertainty C p ≤ before C p - after C p := by
  unfold uncertainty before after
  rw [← sum_sub_distrib]
  exact sum_le_sum fun j _ ↦ count_code (C.lnn p j) (C.rnn p j)
    (C.cno j) (C.cyes j) (C.impossibleL p j) (C.impossibleR p j)

theorem uncertainty_le (p : Path) (hp : p.length < n) : uncertainty C p ≤ branch w p := by
  suffices h : ∀ a : Finset S, ∑ j ∈ a, cost (C.left p j) (C.right p j) ≤
      cost (∑ j ∈ a, C.left p j) (∑ j ∈ a, C.right p j) by
    simpa only [C.lmass p hp,C.rmass p hp,uncertainty,branch] using h univ
  classical
  intro a
  induction a using Finset.induction_on with
  | empty => simp
  | @insert j a h ih =>
    rw [sum_insert h,sum_insert h,sum_insert h]
    exact (add_le_add_right ih _).trans (superadd (C.lnn p j) (C.rnn p j)
      (sum_nonneg fun _ _ ↦ C.lnn p _) (sum_nonneg fun _ _ ↦ C.rnn p _))

theorem observed_nonneg {i : ℕ} (hi : i < n) : 0 ≤ observed C i := by
  rw [observed,sub_nonneg]
  exact layer_le _ _ i fun p hp ↦ uncertainty_le C p (by omega)

variable (P : Potential)

def Compatible (δ : ℝ) : Prop :=
  ∀ p : Path, p.length < n →
    before C p - after C p ≤ P p - (P (false::p) + P (true::p)) + δ * w.val p

theorem observed_layer {δ : ℝ} (h : Compatible C P δ) {i : ℕ} (hi : i < n) :
    drop (total w) i - (drop P i + δ * w.val []) ≤ observed C i := by
  rw [observed,charge w hi]
  apply sub_le_sub_left
  refine (layer_le (uncertainty C) (fun p ↦ P p-(P (false::p)+P (true::p))+δ*w.val p)
    i (fun p hp ↦ (count_local C p).trans (h p (by omega)))).trans ?_
  rw [layer_add,layer_sub,layer_scale,layer_mass w hi.le]
  exact le_rfl

theorem observed_total {δ : ℝ} (h : Compatible C P δ) :
    xlog (w.val []) - layer (total w) n -
      (P [] - layer P n + n * (δ*w.val [])) ≤ ∑ i ∈ range n, observed C i := by
  have e := sum_le_sum (s := range n) fun i hi ↦ observed_layer C P h (mem_range.mp hi)
  rw [sum_sub_distrib,sum_add_distrib,sum_drop,sum_drop,sum_const,card_range,nsmul_eq_mul] at e
  exact e

theorem summary_bound {δ c m : ℝ} (h : Compatible C P δ)
    (hc : 0 < c) (leaf : ∀ p : Path, p.length = n → w.val p ≤ c*w.val [])
    (start : P [] ≤ log m * w.val []) (finish : 0 ≤ layer P n) :
    (-log c-log m-n*δ)*w.val [] ≤ ∑ i ∈ range n, observed C i := by
  refine le_trans ?_ (observed_total C P h)
  have e := layer_le (total w) (fun p ↦ (log c + log (w.val [])) * w.val p) n
    (fun p hp ↦ limit_log hc (w.nn p) (w.nn []) (leaf p hp))
  rw [layer_scale,layer_mass w le_rfl] at e
  unfold xlog
  linarith

end
end BeeKEM.GateFlow
