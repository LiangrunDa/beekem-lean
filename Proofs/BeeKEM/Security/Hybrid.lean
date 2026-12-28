module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Nat.Log
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Proofs.BeeKEM.Security.Hybrid

noncomputable section

variable {A B C : Type*}

def gap (G : A → Bool → ℝ) (a : A) : ℝ :=
  |G a true - G a false|

def output (invert : Bool) (p : ℝ) : ℝ := if invert then 1 - p else p

def Simulates (G : A → Bool → ℝ) (a : A) (p q : ℝ) : Prop :=
  ∃ world invert : Bool, G a world = output invert p ∧ G a (!world) = output invert q

theorem Simulates.eq_gap {G : A → Bool → ℝ} {a : A} {p q : ℝ} (h : Simulates G a p q) :
    |p - q| = gap G a := by
  obtain ⟨w, b, h₁, h₂⟩ := h
  cases w <;> cases b <;> simp_all [gap, output, sub_sub_sub_cancel_left, abs_sub_comm]

theorem telescope (M : Nat → ℝ) (c : Nat) {ε : ℝ}
    (h : ∀ i < c, |M i - M (i+1)| ≤ ε) : |M 0 - M c| ≤ c * ε := by
  induction c with
  | zero => simp
  | succ c ih =>
    have prev := ih (fun i hi ↦ h i (Nat.lt_succ_of_lt hi))
    calc
      |M 0 - M (c+1)| ≤ |M 0 - M c| + |M c - M (c+1)| := abs_sub_le _ _ _
      _ ≤ (c : ℝ) * ε + ε := add_le_add prev (h c (Nat.lt_succ_self _))
      _ = ((c+1 : Nat) : ℝ) * ε := by rw [Nat.cast_succ, add_mul, one_mul]

def Limited (F : (Nat → Bool) → ℝ) (c : Nat) : Prop :=
  ∀ w v, (∀ j < c, w j = v j) → F w = F v

def single (F : (Nat → Bool) → ℝ) (i : Nat) (b : Bool) : ℝ :=
  F fun j ↦ if j < i then false else if j = i then b else true

def mixed (F : (Nat → Bool) → ℝ) (i : Nat) : ℝ := F fun j ↦ decide (i ≤ j)

theorem single_true (F : (Nat → Bool) → ℝ) (i : Nat) : single F i true = mixed F i := by
  unfold single mixed
  congr 1
  funext j
  by_cases h : j < i
  · simp [h, h.not_ge]
  · simp [h, le_of_not_gt h]

theorem single_false (F : (Nat → Bool) → ℝ) (i : Nat) :
    single F i false = mixed F (i+1) := by
  unfold single mixed
  congr 1
  funext j
  rcases lt_trichotomy j i with h | rfl | h
  · simp [h, (show ¬ i + 1 ≤ j by omega)]
  · simp
  · simp [h.ne', h.not_gt, (show i + 1 ≤ j by omega)]

theorem mixed_first (F : (Nat → Bool) → ℝ) : mixed F 0 = F (fun _ ↦ true) := by
  simp [mixed]

theorem Limited.last {F : (Nat → Bool) → ℝ} {c : Nat} (h : Limited F c) :
    mixed F c = F (fun _ ↦ false) := h _ _ fun j hj ↦ by simp [hj.not_ge]

theorem many_to_single {F : (Nat → Bool) → ℝ} {c : Nat} (h : Limited F c) :
    ∃ i, (0 < c → i < c) ∧
      |F (fun _ ↦ true) - F (fun _ ↦ false)| ≤ (c : ℝ) * gap (single F) i := by
  rw [← mixed_first F, ← h.last]
  by_cases hc : 0 < c
  · obtain ⟨i, hi, hmax⟩ :=
      Finset.exists_max_image (Finset.range c) (gap (single F)) ⟨0, Finset.mem_range.mpr hc⟩
    refine ⟨i, fun _ ↦ Finset.mem_range.mp hi, telescope _ _ ?_⟩
    intro j hj
    simpa only [gap, single_true, single_false] using hmax j (Finset.mem_range.mpr hj)
  · have e : c = 0 := by omega
    exact ⟨0, by simp [e]⟩

def Step (G : A → Bool → ℝ) (s : Finset A) (p q : ℝ) : Prop :=
  ∃ a ∈ s, Simulates G a p q

inductive SinglePath (G : B → Bool → ℝ) (E : C → Bool → ℝ) (bs : Finset B) (cs : Finset C) :
    Nat → ℝ → ℝ → Prop where
  | zero (p : ℝ) : SinglePath G E bs cs 0 p p
  | layers (m : Nat) (f g b a : Nat → ℝ)
      (forward : ∀ j < m+1, Step G bs (f j) (g j) ∧ Step E cs (g j) (f (j+1)))
      (root : Step G bs (f (m+1)) (b m))
      (backward : ∀ j < m, Step E cs (b (j+1)) (a j) ∧ Step G bs (a j) (b j)) :
      SinglePath G E bs cs (m+1) (f 0) (b 0)

def Many (G : B → Bool → ℝ) (E : C → Bool → ℝ) (bs : Finset B) (cs : Finset C)
    (c n : Nat) (real ideal : ℝ) : Prop :=
  ∃ M : Nat → ℝ, M 0 = real ∧ M c = ideal ∧
    ∀ i < c, ∃ h ≤ Nat.clog 2 (n+1), SinglePath G E bs cs h (M i) (M (i+1))

variable {G : B → Bool → ℝ} {E : C → Bool → ℝ} {bs : Finset B} {cs : Finset C}
  {c n h : Nat} {r t : ℝ} {β : B} {γ : C}

theorem Step.le (sim : Step G bs r t) (best : ∀ b ∈ bs, gap G b ≤ gap G β) :
    |r - t| ≤ gap G β := by
  obtain ⟨a, ha, hab⟩ := sim
  exact hab.eq_gap.trans_le (best a ha)

theorem SinglePath.counted (sim : SinglePath G E bs cs h r t)
    (bestG : ∀ b ∈ bs, gap G b ≤ gap G β) (bestE : ∀ a ∈ cs, gap E a ≤ gap E γ) :
    |r - t| ≤ ((2*h : Nat) : ℝ) * gap G β + ((h + (h-1) : Nat) : ℝ) * gap E γ := by
  cases sim with
  | zero => simp
  | layers m f g b a forward root backward =>
    have fwd : |f 0 - f (m+1)| ≤ ((m+1 : Nat) : ℝ) * (gap G β + gap E γ) := by
      apply telescope
      intro j hj
      obtain ⟨hs, he⟩ := forward j hj
      exact (abs_sub_le _ (g j) _).trans (add_le_add (hs.le bestG) (he.le bestE))
    have bwd : |b m - b 0| ≤ (m : ℝ) * (gap E γ + gap G β) := by
      rw [abs_sub_comm]
      apply telescope
      intro j hj
      obtain ⟨he, hs⟩ := backward j hj
      rw [abs_sub_comm]
      exact (abs_sub_le _ (a j) _).trans (add_le_add (he.le bestE) (hs.le bestG))
    calc
      |f 0 - b 0| ≤ |f 0 - f (m+1)| + |f (m+1) - b 0| := abs_sub_le _ _ _
      _ ≤ |f 0 - f (m+1)| + (|f (m+1) - b m| + |b m - b 0|) :=
        add_le_add le_rfl (abs_sub_le _ _ _)
      _ ≤ ((m+1 : Nat) : ℝ) * (gap G β + gap E γ) +
          (gap G β + (m : ℝ) * (gap E γ + gap G β)) :=
        add_le_add fwd (add_le_add (root.le bestG) bwd)
      _ = _ := by
        rw [Nat.add_sub_cancel]
        push_cast
        ring

theorem SinglePath.bound (sim : SinglePath G E bs cs h r t)
    (bestG : ∀ b ∈ bs, gap G b ≤ gap G β) (bestE : ∀ a ∈ cs, gap E a ≤ gap E γ)
    {d : Nat} (hd : h ≤ d) :
    |r - t| ≤ 2 * (d : ℝ) * (gap G β + gap E γ) := by
  have hG : ((2*h : Nat) : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast (show 2*h ≤ 2*d by omega)
  have hE : ((h + (h-1) : Nat) : ℝ) ≤ 2 * (d : ℝ) := by
    exact_mod_cast (show h + (h-1) ≤ 2*d by omega)
  rw [mul_add]
  exact (sim.counted bestG bestE).trans (add_le_add
    (mul_le_mul_of_nonneg_right hG (abs_nonneg _))
    (mul_le_mul_of_nonneg_right hE (abs_nonneg _)))

theorem Many.of_limited {F : (Nat → Bool) → ℝ} (hf : Limited F c)
    (sim : ∀ i < c, ∃ h ≤ Nat.clog 2 (n+1),
      SinglePath G E bs cs h (single F i true) (single F i false)) :
    Many G E bs cs c n (F fun _ ↦ true) (F fun _ ↦ false) :=
  ⟨mixed F, mixed_first F, hf.last, by simpa only [single_true, single_false] using sim⟩

theorem Many.bound (sim : Many G E bs cs c n r t)
    (bestG : ∀ b ∈ bs, gap G b ≤ gap G β) (bestE : ∀ a ∈ cs, gap E a ≤ gap E γ) :
    |r - t| ≤ 2 * (c : ℝ) * (Nat.clog 2 (n+1) : ℝ) * (gap G β + gap E γ) := by
  obtain ⟨M, rfl, rfl, paths⟩ := sim
  calc
    |M 0 - M c| ≤ (c : ℝ) * (2 * (Nat.clog 2 (n+1) : ℝ) * (gap G β + gap E γ)) := by
      apply telescope
      intro j hj
      obtain ⟨height, le, path⟩ := paths j hj
      exact path.bound bestG bestE le
    _ = _ := by ring

theorem exists_best [Nonempty A] (s : Finset A) (H : A → Bool → ℝ) :
    ∃ a, (s.Nonempty → a ∈ s) ∧ ∀ a' ∈ s, gap H a' ≤ gap H a := by
  by_cases hs : s.Nonempty
  · obtain ⟨a, ha, h⟩ := Finset.exists_max_image s (gap H) hs
    exact ⟨a, fun _ ↦ ha, h⟩
  · obtain ⟨a⟩ := ‹Nonempty A›
    exact ⟨a, fun h ↦ (hs h).elim, fun a' ha' ↦ (hs ⟨a', ha'⟩).elim⟩

theorem bound [Nonempty B] [Nonempty C] {real ideal : Nat → ℝ}
    (sim : ∀ κ, 1 ≤ κ → Many G E bs cs c n (real κ) (ideal κ)) :
    ∃ b : B, ∃ a : C, ∀ κ, 1 ≤ κ →
      |real κ - ideal κ| ≤
        2 * (c : ℝ) * (Nat.clog 2 (n+1) : ℝ) * (gap G b + gap E a) := by
  obtain ⟨b, _, hG⟩ := exists_best bs G
  obtain ⟨a, _, hE⟩ := exists_best cs E
  exact ⟨b, a, fun κ hk ↦ (sim κ hk).bound hG hE⟩

theorem bound_of_limited [Nonempty B] [Nonempty C] {F : Nat → (Nat → Bool) → ℝ}
    (lim : ∀ κ, 1 ≤ κ → Limited (F κ) c)
    (sim : ∀ κ, 1 ≤ κ → ∀ i < c, ∃ h ≤ Nat.clog 2 (n+1),
      SinglePath G E bs cs h (single (F κ) i true) (single (F κ) i false)) :
    ∃ b : B, ∃ a : C, ∀ κ, 1 ≤ κ →
      |F κ (fun _ ↦ true) - F κ (fun _ ↦ false)| ≤
        2 * (c : ℝ) * (Nat.clog 2 (n+1) : ℝ) * (gap G b + gap E a) :=
  bound (real := fun κ ↦ F κ (fun _ ↦ true)) (ideal := fun κ ↦ F κ (fun _ ↦ false))
    (fun κ hk ↦ Many.of_limited (lim κ hk) (sim κ hk))

theorem fair_success_bound [Nonempty B] [Nonempty C] {real ideal idealZero : Nat → ℝ}
    (sim : ∀ κ, 1 ≤ κ → Many G E bs cs c n (real κ) (ideal κ))
    (disjoint : ∀ κ, 1 ≤ κ → idealZero κ + ideal κ ≤ 1) :
    ∃ b : B, ∃ a : C, ∀ κ, 1 ≤ κ →
      (real κ + idealZero κ) / 2 ≤
        1/2 + (c : ℝ) * (Nat.clog 2 (n+1) : ℝ) * (gap G b + gap E a) := by
  obtain ⟨b, a, h⟩ := bound sim
  refine ⟨b, a, fun κ hk ↦ ?_⟩
  have le := (le_abs_self _).trans (h κ hk)
  calc
    (real κ + idealZero κ) / 2 = ((idealZero κ + ideal κ) + (real κ - ideal κ)) / 2 := by ring
    _ ≤ (1 + 2 * (c : ℝ) * (Nat.clog 2 (n+1) : ℝ) * (gap G b + gap E a)) / 2 :=
      div_le_div_of_nonneg_right (add_le_add (disjoint κ hk) le) zero_le_two
    _ = _ := by ring

end
end Proofs.BeeKEM.Security.Hybrid
