module

public import Scratch.BeeKEMPPT.Research.fresh_machine.Registers

@[expose] public section

namespace BeeKEM.GateFlow

open Finset Real

noncomputable section

variable {n : ℕ}

theorem lesser_cost (a b : ℝ) : cost a b = cost (min a b) (a+b-min a b) := by
  rcases le_total a b with h|h
  · rw [min_eq_left h,add_sub_cancel_left]
  · rw [min_eq_right h,add_sub_cancel_right]
    unfold cost
    rw [add_comm]
    ring

theorem predict_cells {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    cost (a+c) (b+d) ≤ cost (a+b) (c+d) +
      cost (min a b + min c d) ((a+b)+(c+d)-(min a b + min c d)) := by
  have lb : 0 ≤ a+b-min a b := by linarith [min_le_left a b]
  have ld : 0 ≤ c+d-min c d := by linarith [min_le_left c d]
  have t := superadd (le_min ha hb) lb (le_min hc hd) ld
  rw [← lesser_cost,← lesser_cost,
    show a+b-min a b+(c+d-min c d) = (a+b)+(c+d)-(min a b+min c d) by ring] at t
  linarith [joint_cost a b c d,cost_nonneg ha hc,cost_nonneg hb hd]

def Linked (w : Mass n) (g h : Gate n) (err : Potential) (p : Path) : Prop :=
  ∃ a b c d : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧
    g.1.val p = a+b ∧ g.2.val p = c+d ∧ h.1.val p = a+c ∧ h.2.val p = b+d ∧
    w.val p = (a+b)+(c+d) ∧ err p = min a b + min c d

theorem linked_bounds {w : Mass n} {g h : Gate n} {err : Potential} {p : Path}
    (l : Linked w g h err p) :
    0 ≤ err p ∧ 2*err p ≤ w.val p ∧
      entropy h p ≤ entropy g p + cost (err p) (w.val p - err p) := by
  obtain ⟨a,b,c,d,ha,hb,hc,hd,x,y,z,r,u,v⟩ := l
  rw [entropy,entropy,x,y,z,r,u,v]
  exact ⟨add_nonneg (le_min ha hb) (le_min hc hd),
    by linarith [min_le_left a b,min_le_right a b,min_le_left c d,min_le_right c d],
    predict_cells ha hb hc hd⟩

theorem layer_cost (u v : Potential) (k : ℕ)
    (nn : ∀ p : Path, p.length = k → 0 ≤ u p ∧ 0 ≤ v p) :
    layer (fun p ↦ cost (u p) (v p)) k ≤ cost (layer u k) (layer v k) := by
  induction k generalizing u v with
  | zero => exact le_rfl
  | succ k ih =>
    rw [layer,layer,layer]
    let f := fun p ↦ u (false::p)+u (true::p)
    let g := fun p ↦ v (false::p)+v (true::p)
    have l (p : Path) (hp : p.length = k) := nn (false::p) (by simp [hp])
    have r (p : Path) (hp : p.length = k) := nn (true::p) (by simp [hp])
    refine le_trans ?_ (ih f g (fun p hp ↦ ⟨add_nonneg (l p hp).1 (r p hp).1,
      add_nonneg (l p hp).2 (r p hp).2⟩))
    exact layer_le _ _ _ fun p hp ↦ superadd (l p hp).1 (l p hp).2 (r p hp).1 (r p hp).2

theorem predicted_step {w : Mass n} (root : w.val [] = 1)
    {g h : Gate n} {err : Potential} {k : ℕ} (hk : k ≤ n)
    (fit : ∀ p : Path, p.length = k → Linked w g h err p) :
    0 ≤ layer err k ∧ 2*layer err k ≤ 1 ∧ layer (entropy h) k ≤
      layer (entropy g) k + cost (layer err k) (1-layer err k) := by
  have t := fun p hp ↦ linked_bounds (fit p hp)
  have a := layer_le (fun _ ↦ 0) err k (fun p hp ↦ (t p hp).1)
  have b := layer_le (fun p ↦ 2*err p) w.val k (fun p hp ↦ (t p hp).2.1)
  rw [layer_zero] at a
  rw [layer_scale,layer_mass w hk,root] at b
  have c := layer_le _ _ k (fun p hp ↦ (t p hp).2.2)
  rw [layer_add] at c
  refine ⟨a,b,c.trans (add_le_add_right ?_ _)⟩
  have m : layer (fun p ↦ w.val p - err p) k = 1 - layer err k := by
    rw [eq_sub_iff_add_eq,← layer_add]
    rw [← root,← layer_mass w hk]
    exact layer_eq _ _ _ fun p _ ↦ sub_add_cancel _ _
  rw [← m]
  exact layer_cost _ _ _ fun p hp ↦ ⟨(t p hp).1,by linarith [(t p hp).2.1,(t p hp).1]⟩

def mistakes (err : ℕ → Potential) (n : ℕ) :=
  ∑ i ∈ range n, layer (err i) (i+1)

theorem predicted_bound (w : Mass n) (root : w.val [] = 1)
    (R : ℕ → Gate n) (err : ℕ → Potential)
    (fit : ∀ i < n, ∀ p : Path, p.length = i+1 → Linked w (R i) (R (i+1)) (err i) p) :
    (∑ i ∈ range n, gain (R i) i) ≤ entropy (R 0) [] +
      cost (mistakes err n) (n - mistakes err n) := by
  let h := fun i ↦ layer (entropy (R i)) i
  let d := fun i ↦ layer (err i) (i+1)
  have q := fun i hi ↦ predicted_step root hi (fit i hi)
  have step : ∀ i < n, gain (R i) i + (h (i+1) - h i) ≤ cost (d i) (1-d i) := by
    intro i hi
    unfold h gain drop d
    linarith [(q i hi).2.2]
  have s := sum_le_sum (s := range n) (fun i hi ↦ step i (mem_range.mp hi))
  rw [sum_add_distrib,sum_range_sub] at s
  have e : h 0 = entropy (R 0) [] := rfl
  have z : 0 ≤ h n := layer_nn _ _ (entropy_nn _)
  have b := fold_cost d n fun i hi ↦ ⟨(q i hi).1,by unfold d; linarith [(q i hi).2.1]⟩
  unfold mistakes
  unfold d at b s
  linarith

end
end BeeKEM.GateFlow
