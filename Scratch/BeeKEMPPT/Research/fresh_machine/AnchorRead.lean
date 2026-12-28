module

public import Scratch.BeeKEMPPT.Research.fresh_machine.AnchorSmooth

@[expose] public section

namespace BeeKEM.GateFlow

open Finset Real

noncomputable section

variable {K : Type} [Fintype K]

def Compared (Q f : K → ℝ) (a c d : ℝ) : Prop :=
  ∃ p : K → ℝ, Dist p ∧ (∀ k, Q k = 0 → p k = 0) ∧ divergence p Q ≤ d ∧
    CircuitCost a (meanOf p f) c

theorem smooth_comparison {A L : Type} [Fintype A] [Fintype L] [DecidableEq A]
    {p r f : K → ℝ} (hp : Dist p) (hr : Dist r) (g : L → K → A) (v : L → A → ℝ)
    (law : ∀ k, r k = ∏ l, v l (g l k))
    {d γ : ℝ} (hd : 1 ≤ d) (hg : 0 < γ) (hv : ∀ l a, v l a ∈ Set.Icc (0:ℝ) 1)
    (small : lawEntropy r ≤ lawEntropy p)
    {a c : ℝ} (pay : CircuitCost a (meanOf p f) c) :
    Compared (smoothing g v d γ) f a c
      (Fintype.card L * γ + (∑ l, marginalError p r (g l)) * ceilingLog d γ) := by
  exact ⟨p,hp,fun k z ↦ ((smoothing_pos g v hd hg hv k).ne' z).elim,
    smooth_divergence hr g v law hd hg hv small,pay⟩

theorem compared_close {Q f : K → ℝ} {a c d s : ℝ}
    (q : Dist Q) (h : Compared Q f a c d) (unit : ∀ k, |f k| ≤ 1) (hs : 0 < s) :
    |a-meanOf Q f| ≤ 2*c+(d+s^2)/s := by
  obtain ⟨p,hp,support,fee,pay⟩ := h
  refine (abs_sub_le a (meanOf p f) (meanOf Q f)).trans (add_le_add (cost_bound pay) ?_)
  rw [le_div_iff₀ hs,mul_comm]
  exact (gap_cost hp q support unit hs.le).trans (add_le_add fee le_rfl)

theorem pulse_mean (n : ℕ) (Q : Path → K → ℝ) (a : Path → K → ℝ) (p : Path) :
    pulse n (fun w ↦ meanOf (Q w) (a p)) p = tilt n (fun k w ↦ Q w k) a p := by
  have e (v : Path) : conditional n (fun w ↦ meanOf (Q w) (a p)) v =
      ∑ k, a p k * conditional n (fun w ↦ Q w k) v := by
    unfold meanOf conditional
    rw [suffix_total (fun k w ↦ Q w k * a p k)]
    refine sum_congr rfl fun k _ ↦ ?_
    simp_rw [mul_comm _ (a p k)]
    exact suffix_scale _ _ _ _
  rw [pulse,e,e,tilt,← sum_sub_distrib,div_eq_mul_inv,sum_mul]
  exact sum_congr rfl fun k _ ↦ by unfold pulse; ring

def comparisonFee (c d : Potential) (s : ℝ) (w : Path) := 2*c w + (d w+s^2)/s

theorem anchor_read [Nonempty K] (n : ℕ) (S : Potential) (F C D : ℕ → Potential)
    (Q : Path → K → ℝ) (a : ℕ → Path → K → ℝ) {s t ε : ℝ}
    (hs : 0 < s) (ht : 0 ≤ t)
    (score : ∀ i < n, Oriented n i S (F i) ε)
    (q : ∀ w : Path, w.length = n → Dist (Q w))
    (unit : ∀ i < n, ∀ p : Path, p.length = i → ∀ k, |a i p k| ≤ 1)
    (link : ∀ i < n, ∀ p : Path, p.length = i → ∀ w : Path, w.length = n → Follows p w →
      Compared (Q w) (a i p) (F i w) (C i w) (D i w)) :
    n*t*(ε*levelMean S n) ≤ log (Fintype.card K) + n*(t^2/2) +
      t*(∑ i ∈ range n, levelMean (comparisonFee (C i) (D i) s) n) := by
  have r : Simplex n (fun k w ↦ Q w k) := q
  refine (advice_read n S F _ a ht score r (fun i hi p hp k ↦
    abs_le.mp (unit i hi p hp k))).trans ?_
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ ht
  refine sum_le_sum ?_
  intro i hmem
  have hi := mem_range.mp hmem
  rw [← canonical_prefix n (comparisonFee (C i) (D i) s) hi.le]
  refine level_order _ _ _ ?_
  intro p hp
  rw [remainder,← pulse_mean]
  exact pulse_dominated (by omega) (fun w hw u ↦
    compared_close (q w hw) (link i hi p hp w hw u) (unit i hi p hp) hs)

end
end BeeKEM.GateFlow
