module

public import Scratch.BeeKEMPPT.Research.fresh_machine.SuffixRead

@[expose] public section

namespace BeeKEM.GateFlow

open Finset

noncomputable section

variable {K : Type} [Fintype K]

def energy (f : K → Potential) (p : Path) := ∑ k, (f k p)^2

def pending (n : ℕ) (f : K → Potential) (p : Path) :=
  conditional n (energy f) p - powerAt n f p

theorem power_split (n : ℕ) (f : K → Potential) (p : Path) (hp : p.length < n) :
    powerAt n f p + pulsePower n f p =
      (powerAt n f (false::p) + powerAt n f (true::p))/2 := by
  unfold powerAt pulsePower
  rw [← sum_add_distrib,← sum_add_distrib,div_eq_mul_inv,sum_mul]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [fair_split n (f k) p hp,pulse]
  ring

theorem pending_step (n : ℕ) (f : K → Potential) (p : Path) (hp : p.length < n) :
    pending n f p = pulsePower n f p + (pending n f (false::p)+pending n f (true::p))/2 := by
  unfold pending
  rw [fair_split n (energy f) p hp]
  linarith [power_split n f p hp]

theorem pending_sum (n : ℕ) (f : K → Potential) {i : ℕ} (hi : i < n) :
    levelMean (pending n f) i =
      levelMean (pulsePower n f) i + levelMean (pending n f) (i+1) := by
  rw [← level_shift,← level_addition]
  exact le_antisymm (level_order _ _ _ fun p hp ↦ (pending_step n f p (by omega)).le)
    (level_order _ _ _ fun p hp ↦ (pending_step n f p (by omega)).ge)

theorem pending_done (n : ℕ) (f : K → Potential) : levelMean (pending n f) n = 0 := by
  rw [show (0:ℝ) = levelMean (fun _ ↦ 0) n from (suffix_const _ _ _).symm]
  have z (p : Path) (hp : p.length = n) : pending n f p = 0 := by
    simp [pending,energy,powerAt,conditional,hp,suffix]
  exact le_antisymm (level_order _ _ _ fun p hp ↦ (z p hp).le)
    (level_order _ _ _ fun p hp ↦ (z p hp).ge)

def increase (n : ℕ) (R : ℕ → K → Potential) (i : ℕ) :=
  levelMean (pending n (R (i+1))) (i+1) - levelMean (pending n (R i)) (i+1)

theorem exact_spending (n : ℕ) (R : ℕ → K → Potential) :
    (∑ i ∈ range n, levelMean (pulsePower n (R i)) i) =
      pending n (R 0) [] + ∑ i ∈ range n, increase n R i := by
  let v := fun i ↦ levelMean (pending n (R i)) i
  have a (i : ℕ) (hi : i ∈ range n) :
      levelMean (pulsePower n (R i)) i = increase n R i - (v (i+1)-v i) := by
    unfold v increase
    linarith [pending_sum n (R i) (mem_range.mp hi)]
  rw [sum_congr rfl a,sum_sub_distrib,sum_range_sub]
  unfold v
  rw [pending_done]
  change _ - (0-pending n (R 0) []) = _
  ring

theorem variation_read (n : ℕ) (S : Potential) (F : ℕ → Potential)
    (R : ℕ → K → Potential) (a : ℕ → Path → K → ℝ) {t ε : ℝ} (ht : 0 ≤ t)
    (h : ∀ i < n, Oriented n i S (F i) ε) :
    (n:ℝ)*(2*t*(ε*levelMean S n)) ≤
      (pending n (R 0) [] + ∑ i ∈ range n, increase n R i) +
      t^2*(∑ i ∈ range n, levelMean (normCharge (a i)) i) +
      2*t*(∑ i ∈ range n, levelMean (remainder n (F i) (R i) (a i)) i) :=
  suffix_read n S F R a ht h (exact_spending n R).le

end
end BeeKEM.GateFlow
