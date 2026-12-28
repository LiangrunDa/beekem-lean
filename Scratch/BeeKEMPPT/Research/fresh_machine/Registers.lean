module

public import Scratch.BeeKEMPPT.Research.fresh_machine.GreedyPrice

@[expose] public section

namespace BeeKEM.GateFlow

open Finset Real

noncomputable section

variable {n : ℕ}

def flips (L : PairLaw n) := L.b.val [] + L.c.val []

theorem flips_nonneg (L : PairLaw n) : 0 ≤ flips L := add_nonneg (L.b.nn _) (L.c.nn _)

theorem flips_le (L : PairLaw n) (h : tableMass L [] = 1) : flips L ≤ 1 := by
  unfold tableMass at h
  unfold flips
  linarith [L.a.nn [],L.d.nn []]

theorem forward_flips (L : PairLaw n) (h : tableMass L [] = 1) :
    forward L [] ≤ cost (flips L) (1-flips L) := by
  have e : 1-flips L = L.a.val [] + L.d.val [] := by
    unfold tableMass at h
    unfold flips
    linarith
  rw [e,flips]
  have q := superadd (L.b.nn []) (L.a.nn []) (L.c.nn []) (L.d.nn [])
  have r : cost (L.b.val []) (L.a.val []) = cost (L.a.val []) (L.b.val []) := by
    unfold cost
    rw [add_comm]
    ring
  rw [r] at q
  exact q

theorem entropy_step (L : PairLaw n) (p : Path) :
    entropy (output L) p ≤ entropy (input L) p + forward L p := by
  have h : 0 ≤ backward L p :=
    add_nonneg (entropy_nn (L.a,L.c) _) (entropy_nn (L.b,L.d) _)
  have e := congrFun (chain L) p
  exact (le_add_of_nonneg_right h).trans_eq e.symm

theorem in_layer (L : PairLaw n) (k : ℕ) (hk : k ≤ n) :
    layer (entropy (output L)) k ≤ layer (entropy (input L)) k + forward L [] := by
  have h := layer_le _ _ k (fun p _ ↦ entropy_step L p)
  rw [layer_add] at h
  refine h.trans (add_le_add_right ?_ _)
  have q : 0 ≤ ∑ i ∈ range k, drop (forward L) i := by
      exact sum_nonneg fun i hi ↦ (le_max_right _ _).trans (toll L ((mem_range.mp hi).trans_le hk))
  rw [sum_drop] at q
  exact sub_nonneg.mp q

theorem fold_cost (u : ℕ → ℝ) (k : ℕ) (h : ∀ i < k, 0 ≤ u i ∧ u i ≤ 1) :
    (∑ i ∈ range k, cost (u i) (1-u i)) ≤
      cost (∑ i ∈ range k, u i) (k-∑ i ∈ range k, u i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have small : ∀ i < k, 0 ≤ u i ∧ u i ≤ 1 := fun i hi ↦ h i (by omega)
    have a : 0 ≤ ∑ i ∈ range k, u i := sum_nonneg fun i hi ↦ (small i (mem_range.mp hi)).1
    have b : 0 ≤ k - ∑ i ∈ range k, u i := by
      have r := sum_le_sum (s := range k) (fun i hi ↦ (small i (mem_range.mp hi)).2)
      simpa [sub_nonneg] using r
    have d := h k (by omega)
    rw [sum_range_succ,sum_range_succ,Nat.cast_add_one,
      show (k:ℝ)+1-((∑ i ∈ range k, u i)+u k) = k-(∑ i ∈ range k, u i)+(1-u k) by ring]
    exact (add_le_add_left (ih small) _).trans (superadd a b d.1 (sub_nonneg.mpr d.2))

variable (R : ℕ → Gate n) (L : ℕ → PairLaw n)

theorem register_exact
    (initial : (R 0).1.val [] + (R 0).2.val [] = 1)
    (fit : ∀ i < n, input (L i) = R i ∧ output (L i) = R (i+1))
    (size : ∀ i < n, tableMass (L i) [] = 1) :
    (∑ i ∈ range n, gain (R i) i) ≤ log 2 +
      cost (∑ i ∈ range n, flips (L i)) (n-∑ i ∈ range n, flips (L i)) := by
  let h := fun i ↦ layer (entropy (R i)) i
  have step : ∀ i < n, gain (R i) i + (h (i+1) - h i) ≤ cost (flips (L i)) (1-flips (L i)) := by
    intro i hi
    have k := in_layer (L i) (i+1) hi
    rw [(fit i hi).1,(fit i hi).2] at k
    unfold h gain drop
    linarith [forward_flips (L i) (size i hi)]
  have q := sum_le_sum (s := range n) (fun i hi ↦ step i (mem_range.mp hi))
  rw [sum_add_distrib,sum_range_sub] at q
  have e : h 0 ≤ log 2 := by
    have a := ceiling ((R 0).1.nn []) ((R 0).2.nn [])
    rw [initial,one_mul] at a
    exact a
  have z : 0 ≤ h n := layer_nn _ _ (entropy_nn _)
  have b := fold_cost (fun i ↦ flips (L i)) n fun i hi ↦
    ⟨flips_nonneg _,flips_le _ (size i hi)⟩
  linarith

theorem rare_code {D M d : ℝ} (h : 0 ≤ D) (q : D ≤ M) (u : 0 < d) :
    cost D (M-D) ≤ D*log (d+1) + M/d := by
  have w : (1:ℝ)/(d+1) + d/(d+1) = 1 := by
    rw [← add_div,add_comm,div_self (by positivity)]
  have a := major h (sub_nonneg.mpr q) (by positivity) (by positivity) w
  have eq : log (d/(d+1)) = -log ((d+1)/d) := by rw [← log_inv,inv_div]
  rw [one_div,log_inv,eq] at a
  have b : log ((d+1)/d) ≤ 1/d := by
    refine (log_le_sub_one_of_pos (by positivity)).trans_eq ?_
    field_simp
    ring
  have c := mul_le_mul_of_nonneg_left b (sub_nonneg.mpr q)
  have e : 0 ≤ D/d := div_nonneg h u.le
  simp only [div_eq_mul_inv] at a c e ⊢
  linarith

theorem register_bound (hn : 0 < n)
    (initial : (R 0).1.val [] + (R 0).2.val [] = 1)
    (fit : ∀ i < n, input (L i) = R i ∧ output (L i) = R (i+1))
    (size : ∀ i < n, tableMass (L i) [] = 1)
    {b : ℝ} (bound : ∑ i ∈ range n, flips (L i) ≤ b) :
    (∑ i ∈ range n, gain (R i) i) ≤ log 2 + 1 + b*log (n+1) := by
  have h : 0 ≤ ∑ i ∈ range n, flips (L i) := sum_nonneg fun _ _ ↦ flips_nonneg _
  have q : (∑ i ∈ range n, flips (L i)) ≤ n := by
    have a := sum_le_sum (s := range n) fun i hi ↦ flips_le _ (size i (mem_range.mp hi))
    simpa using a
  have u : (0:ℝ) < n := by exact_mod_cast hn
  have a := rare_code h q u
  rw [div_self u.ne'] at a
  have c : 0 ≤ log ((n:ℝ)+1) := log_nonneg (by linarith)
  linarith [register_exact R L initial fit size,mul_le_mul_of_nonneg_right bound c]

def bitFee (N : ℕ) (g : Gate n) := fee N (g.1.val []) (g.2.val [])

theorem reserve_step (T : PairLaw n) (full : tableMass T [] = 1)
    {N : ℕ} (hN : 0 < N) {d κ x y : ℝ} (u : 0 < d) (k : log (d+1) ≤ κ)
    (changed : flips T ≤ x-y) :
    bitFee N (output T) + κ*y ≤ entropy (input T) [] + κ*x + 1/d + 4/N := by
  have a := rare_code (flips_nonneg T) (flips_le T full) u
  have b := fee_upper hN ((output T).1.nn []) ((output T).2.nn [])
  have eq : (output T).1.val [] + (output T).2.val [] = 1 := by
    change (T.a.val [] + T.c.val []) + (T.b.val [] + T.d.val []) = 1
    unfold tableMass at full
    linarith
  rw [eq,mul_one] at b
  have v := entropy_step T []
  unfold entropy at v
  have pos : 0 ≤ κ := (log_nonneg (by linarith : 1 ≤ d+1)).trans k
  unfold bitFee entropy
  linarith [forward_flips T full,mul_le_mul_of_nonneg_left k (flips_nonneg T),
    mul_le_mul_of_nonneg_left changed pos]

def matchesBranch (T : PairLaw n) (g : Gate 1) (b : Bool) : Prop :=
  g.1.val [b] = (input T).1.val [] * (1/2) ∧
  g.2.val [b] = (input T).2.val [] * (1/2)

theorem branch_entropy {T : PairLaw n} {g : Gate 1} {b : Bool} (h : matchesBranch T g b) :
    entropy g [b] = entropy (input T) [] * (1/2) := by
  rw [entropy,entropy,h.1,h.2,cost_scale]

theorem reserve_dual (T U : PairLaw n)
    (ht : tableMass T [] = 1) (hu : tableMass U [] = 1)
    {N : ℕ} (hN : 0 < N) {d κ x y z w : ℝ} (u : 0 < d) (k : log (d+1) ≤ κ)
    (ct : flips T ≤ x-y) (cu : flips U ≤ z-w)
    (g : Gate 1) (lo : matchesBranch T g false) (hi : matchesBranch U g true) :
    (bitFee N (output T) + κ*y + (bitFee N (output U) + κ*w))/2 + gain g 0 ≤
      bitFee N g + κ*((x+z)/2) + 1/d + 4/N := by
  have a := reserve_step T ht hN u k ct
  have b := reserve_step U hu hN u k cu
  have c : entropy g [] ≤ bitFee N g := fee_lower N (g.1.nn []) (g.2.nn [])
  change _ + (entropy g [] - (entropy g [false]+entropy g [true])) ≤ _
  rw [branch_entropy lo,branch_entropy hi]
  linarith

end
end BeeKEM.GateFlow
