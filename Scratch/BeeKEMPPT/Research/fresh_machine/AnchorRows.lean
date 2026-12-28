module

public import Scratch.BeeKEMPPT.Research.fresh_machine.AnchorOrder

@[expose] public section

namespace BeeKEM.GateFlow

open Finset Real Function

noncomputable section

variable {K X : Type} [Fintype K] [DecidableEq K] [Fintype X]

theorem projected_dist {r : X → ℝ} (hr : Dist r) (readCode : X → K) :
    Dist (projectMass r readCode) := by
  refine ⟨project_nn r readCode hr.1,?_⟩
  simpa only [meanOf,Function.comp_apply,mul_one,hr.2] using
    (mean_project r readCode (fun _ ↦ 1)).symm

theorem projected_read [Nonempty K] (n : ℕ) (S : Potential) (F C D : ℕ → Potential)
    (Q : Path → X → ℝ) (readCode : Path → X → K) (a : ℕ → Path → K → ℝ) {s t ε : ℝ}
    (hs : 0 < s) (ht : 0 ≤ t)
    (score : ∀ i < n, Oriented n i S (F i) ε)
    (q : ∀ w : Path, w.length = n → Dist (Q w))
    (unit : ∀ i < n, ∀ p : Path, p.length = i → ∀ k, |a i p k| ≤ 1)
    (link : ∀ i < n, ∀ p : Path, p.length = i → ∀ w : Path, w.length = n → Follows p w →
      Compared (Q w) (a i p ∘ readCode w) (F i w) (C i w) (D i w)) :
    n*t*(ε*levelMean S n) ≤ log (Fintype.card K) + n*(t^2/2) +
      t*(∑ i ∈ range n, levelMean (comparisonFee (C i) (D i) s) n) := by
  let R := fun k w ↦ projectMass (Q w) (readCode w) k
  have r : Simplex n R := fun w hw ↦ projected_dist (q w hw) _
  refine (advice_read n S F R a ht score r (fun i hi p hp k ↦
    abs_le.mp (unit i hi p hp k))).trans ?_
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ ht
  refine sum_le_sum ?_
  intro i hmem
  have hi := mem_range.mp hmem
  rw [← canonical_prefix n (comparisonFee (C i) (D i) s) hi.le]
  refine level_order _ _ _ ?_
  intro p hp
  rw [remainder,← pulse_mean n (fun w ↦ projectMass (Q w) (readCode w))]
  refine pulse_dominated (by omega) ?_
  intro w hw u
  rw [← mean_project]
  exact compared_close (q w hw) (link i hi p hp w hw u)
    (fun k ↦ unit i hi p hp _) hs

variable {L E A : Type} [LinearOrder L] [Fintype L] [Fintype E] [Nonempty E]
  [Fintype A] [DecidableEq A]

def localLaw (g : L → (L → E) → A) (v : L → A → ℝ) (k : L → E) := ∏ l, v l (g l k)

def localPrice (b d : ℕ) (γ : ℝ) (m : Potential) (w : Path) :=
  b * γ + m w * ceilingLog d γ

theorem anchor_rows [Nonempty K] (n : ℕ) (S : Potential) (F C M : ℕ → Potential)
    (g : Path → L → (L → E) → A) (v : Path → L → A → ℝ)
    (readCode : Path → (L → E) → K) (a : ℕ → Path → K → ℝ) {s t ε γ : ℝ}
    (hs : 0 < s) (ht : 0 ≤ t) (hg : 0 < γ)
    (score : ∀ i < n, Oriented n i S (F i) ε)
    (prior : ∀ w : Path, w.length = n → OrderedTables (g w))
    (each : ∀ w : Path, w.length = n → ∀ i k, ∑ e, v w i (g w i (update k i e)) = 1)
    (hv : ∀ w : Path, w.length = n → ∀ l x, v w l x ∈ Set.Icc (0:ℝ) 1)
    (unit : ∀ i < n, ∀ p : Path, p.length = i → ∀ k, |a i p k| ≤ 1)
    (link : ∀ i < n, ∀ p : Path, p.length = i → ∀ w : Path, w.length = n → Follows p w →
      ∃ μ : (L → E) → ℝ, Dist μ ∧ lawEntropy (localLaw (g w) (v w)) ≤ lawEntropy μ ∧
      (∑ l, marginalError μ (localLaw (g w) (v w)) (g w l)) ≤ M i w ∧
      CircuitCost (F i w) (meanOf μ (a i p ∘ readCode w)) (C i w)) :
    n*t*(ε*levelMean S n) ≤ log (Fintype.card K) + n*(t^2/2) +
      t*(∑ i ∈ range n, levelMean (comparisonFee (C i)
        (localPrice (Fintype.card L) (Fintype.card E) γ (M i)) s) n) := by
  have hd : 1 ≤ (Fintype.card E : ℝ) := by exact_mod_cast Fintype.card_pos (α := E)
  refine projected_read n S F C _ (fun w ↦ smoothing (g w) (v w) (Fintype.card E) γ)
    readCode a hs ht score ?_ unit ?_
  · exact fun w hw ↦ smoothed_law _ _ (prior w hw) (each w hw) (fun i x ↦ (hv w hw i x).1) hg
  intro i hi p hp w hw u
  obtain ⟨μ,hμ,small,err,pay⟩ := link i hi p hp w hw u
  have h := product_law _ _ (prior w hw) (each w hw) (fun i x ↦ (hv w hw i x).1)
  obtain ⟨q,hq,cover,fee,close⟩ := smooth_comparison hμ h (g w) (v w)
    (fun _ ↦ rfl) hd hg (hv w hw) small pay
  have pos : 0 ≤ ceilingLog (Fintype.card E) γ := (abs_nonneg _).trans
    (blend_bound hd hg (show (0:ℝ) ∈ Set.Icc (0:ℝ) 1 by constructor <;> norm_num))
  exact ⟨q,hq,cover,fee.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right err pos)),close⟩

end
end BeeKEM.GateFlow
