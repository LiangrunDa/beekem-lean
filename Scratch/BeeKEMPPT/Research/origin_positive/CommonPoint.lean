import Mathlib.Analysis.Convex.Radon
import Mathlib.Analysis.Convex.StrictConvexSpace
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

noncomputable section
namespace Proofs.BeeKEM.Security.CommonPoint

open Finset
open scoped Classical

variable {I A E : Type*} [Fintype I] [DecidableEq I]

def seen (m : I → Bool) (x : I → A) (i : I) : Option A :=
  if m i then some (x i) else none

def cell (K : A → Set E) (p : E) (b : Bool) (a : A) : ℕ :=
  if b = true ∨ p ∈ K a then 1 else 0

def test (K : A → Set E) (m : I → Bool) (p : E) (x : I → A) : ℕ :=
  ∏ i, cell K p (m i) (x i)

def feasible (K : A → Set E) (x : I → A) : Prop := ∃ p, ∀ i, p ∈ K (x i)

def Compressed (K : A → Set E) (d : ℕ) (pick : (I → Option A) → E) : Prop :=
  ∀ x, feasible K x → ∃ s : Finset I, s.card ≤ d ∧
    ∀ m : I → Bool, (∀ i ∈ s, m i = true) → ∀ i, pick (seen m x) ∈ K (x i)

private theorem lower (K : A → Set E) {d : ℕ} {pick : (I → Option A) → E}
    (hc : Compressed K d pick) (x : I → A) :
    (if feasible K x then 2 ^ Fintype.card I else 0) ≤
      2 ^ d * ∑ m, test K m (pick (seen m x)) x := by
  by_cases hx : feasible K x
  · rw [ite_eq_left hx]
    obtain ⟨s, hs, good⟩ := hc x hx
    let z (i : I) (b : Bool) : ℕ := if i ∈ s → b = true then 1 else 0
    have count : (∑ m : I → Bool, ∏ i, z i (m i)) = 2 ^ (Fintype.card I - s.card) := by
      rw [← Fintype.prod_sum z]
      have point (i : I) : (∑ b, z i b) = if i ∈ s then 1 else 2 := by
        by_cases hi : i ∈ s <;> simp [z, hi]
      simp only [point, prod_ite, prod_const_one, one_mul, prod_const]
      have eq : univ.filter (fun i ↦ i ∉ s) = univ \ s := by ext; simp
      rw [eq, card_sdiff_of_subset (subset_univ _), card_univ]
    have bound (m : I → Bool) : (∏ i, z i (m i)) ≤ test K m (pick (seen m x)) x := by
      by_cases hm : ∀ i ∈ s, m i = true
      · have one (i : I) : z i (m i) = 1 := ite_eq_left (hm i)
        simp [one, test, cell, good m hm]
      push Not at hm
      obtain ⟨i, hi, hm⟩ := hm
      rw [prod_eq_zero (mem_univ i) (by simp [z, hi, hm])]
      exact Nat.zero_le _
    have size : s.card ≤ Fintype.card I := card_le_univ _
    calc
      _ = 2 ^ s.card * (∑ m : I → Bool, ∏ i, z i (m i)) := by
        rw [count, ← pow_add, Nat.add_sub_of_le size]
      _ ≤ _ := Nat.mul_le_mul (pow_le_pow_right₀ (by decide) hs)
        (sum_le_sum fun m _ ↦ bound m)
  · simp [hx]

private def swap (m : I → Bool) (v : (I → A) × (I → A)) : (I → A) × (I → A) :=
  (fun i ↦ if m i then v.2 i else v.1 i, fun i ↦ if m i then v.1 i else v.2 i)

private def exchange (A : Type*) (m : I → Bool) :
    ((I → A) × (I → A)) ≃ ((I → A) × (I → A)) :=
  Function.Involutive.toPerm (swap m) (by
    intro v
    ext i <;> cases h : m i <;> simp [swap, h])

variable [Fintype A]

private theorem separate (K : A → Set E) (pick : (I → Option A) → E) (m : I → Bool) :
    Fintype.card (I → A) * (∑ x, test K m (pick (seen m x)) x) =
      ∑ x : I → A, ∑ y : I → A, test K m (pick (seen m x)) y := by
  let g (v : (I → A) × (I → A)) := test K m (pick (seen m v.1)) v.2
  have eq (x y : I → A) :
      g (exchange A m (x,y)) = test K m (pick (seen m y)) y := by
    change test K m (pick (seen m (swap m (x,y)).1)) (swap m (x,y)).2 = _
    have h : seen m (swap m (x,y)).1 = seen m y := by
      funext i
      cases hi : m i <;> simp [seen, swap, hi]
    rw [h]
    unfold test
    apply prod_congr rfl
    intro i _
    cases hi : m i <;> simp [swap, hi, cell]
  have h := Equiv.sum_comp (exchange A m) g
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  simpa only [eq, sum_const, card_univ, smul_eq_mul, g] using h

private theorem upper [Nonempty A] (K : A → Set E) (pick : (I → Option A) → E) {n : ℕ}
    (hn : ∀ p, (∑ a : A, if p ∈ K a then 1 else 0) ≤ n) :
    (∑ m : I → Bool, ∑ x, test K m (pick (seen m x)) x) ≤
       (Fintype.card A + n) ^ Fintype.card I := by
  let f (_ : I) (b : Bool) := if b then Fintype.card A else n
  have one (m : I → Bool) (p : E) : ∑ y, test K m p y ≤ ∏ i, f i (m i) := by
    unfold test
    rw [← Fintype.prod_sum (fun i a ↦ cell K p (m i) a)]
    apply prod_le_prod
    intro i _
    cases h : m i
    · simpa [cell, f] using hn p
    · simp [cell, f]
  calc
    _ ≤ ∑ m : I → Bool, ∏ i, f i (m i) := by
      apply sum_le_sum
      intro m _
      apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := I → A))
      rw [separate, ← smul_eq_mul, ← card_univ, ← sum_const]
      exact sum_le_sum fun x _ ↦ one m (pick (seen m x))
    _ = _ := by rw [← Fintype.prod_sum f]; simp [f]

theorem compressedBound [Nonempty A] (K : A → Set E) {d n : ℕ}
    {pick : (I → Option A) → E} (hc : Compressed K d pick)
    (hn : ∀ p, (∑ a : A, if p ∈ K a then 1 else 0) ≤ n) :
    2 ^ Fintype.card I * (∑ x : I → A, if feasible K x then 1 else 0) ≤
       2 ^ d * (Fintype.card A + n) ^ Fintype.card I := by
  have h := sum_le_sum (s := univ) fun (x : I → A) _ ↦ lower K hc x
  rw [← mul_sum, sum_comm (f := fun x m ↦ test K m (pick (seen m x)) x)] at h
  refine le_trans ?_ (le_trans h (Nat.mul_le_mul_left _ (upper K pick hn)))
  rw [mul_sum]
  exact sum_le_sum fun x _ ↦ by split <;> simp

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem support {C : Set E} (hC : Convex ℝ C) (F : I → Set E)
    (hf : ∀ i, Convex ℝ (F i)) (p : E) (hp : ∀ i, p ∈ F i)
    (hmin : ∀ q ∈ C, (∀ i, q ∈ F i) → ‖p‖ ≤ ‖q‖) :
    ∃ s : Finset I, s.card ≤ Module.finrank ℝ E ∧
      ∀ q ∈ C, (∀ i ∈ s, q ∈ F i) → ‖p‖ ≤ ‖q‖ := by
  let H : Option I → Set E := fun i ↦ i.elim (C ∩ Metric.ball 0 ‖p‖) F
  have hc : ∀ i ∈ univ, Convex ℝ (H i) := by
    rintro (_ | i) _
    · exact hC.inter (convex_ball _ _)
    · exact hf i
  by_contra! bad
  have small (J : Finset (Option I)) (_ : J ⊆ univ)
      (hJ : J.card ≤ Module.finrank ℝ E + 1) : (⋂ i ∈ J, H i).Nonempty := by
    by_cases hn : none ∈ J
    · let s := univ.filter (fun i ↦ some i ∈ J)
      have hi : s.image some = J.erase none := by
        ext (_ | i) <;> simp [s]
      have hs : s.card ≤ Module.finrank ℝ E := by
        rw [← card_image_of_injective s (Option.some_injective I), hi, card_erase_of_mem hn]
        omega
      obtain ⟨q, hq, hall, hlt⟩ := bad s hs
      refine ⟨q, Set.mem_iInter₂.mpr ?_⟩
      rintro (_ | i) hj
      · exact ⟨hq, by simpa only [Metric.mem_ball, dist_zero_right] using hlt⟩
      · exact hall i (by simp [s, hj])
    · refine ⟨p, Set.mem_iInter₂.mpr ?_⟩
      rintro (_ | i) hj
      · exact (hn hj).elim
      · exact hp i
  obtain ⟨q, hq⟩ := Convex.helly_theorem' hc small
  have ht := Set.mem_iInter₂.mp hq
  have he : q ∈ C ∩ Metric.ball 0 ‖p‖ := ht none (mem_univ _)
  have hz := hmin q he.1 fun i ↦ ht (some i) (mem_univ _)
  exact hz.not_gt (by simpa only [Metric.mem_ball, dist_zero_right] using he.2)

private def region (C : Set E) (K : A → Set E) (z : I → Option A) : Set E :=
  C ∩ ⋂ i, (z i).elim Set.univ K

private def pick (T : Set E) : E :=
  if h : ∃ x ∈ T, IsMinOn norm T x then h.choose else 0

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem pick_spec {T : Set E} (ht : IsCompact T) (hne : T.Nonempty) :
    pick T ∈ T ∧ ∀ q ∈ T, ‖pick T‖ ≤ ‖q‖ := by
  have h : ∃ x ∈ T, IsMinOn norm T x := ht.exists_isMinOn hne continuous_norm.continuousOn
  rw [pick, dite_eq_left h]
  exact ⟨h.choose_spec.1, fun _ hq ↦ h.choose_spec.2 hq⟩

omit [Fintype I] [DecidableEq I] [Fintype A] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] in
private theorem mem_region (C : Set E) (K : A → Set E) (m : I → Bool) (x : I → A) (p : E) :
    p ∈ region C K (seen m x) ↔ p ∈ C ∧ ∀ i, m i = true → p ∈ K (x i) := by
  simp only [region, Set.mem_inter_iff, Set.mem_iInter]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro i
  cases h : m i <;> simp [seen, h]

variable [StrictConvexSpace ℝ E]

theorem convexBound [Nonempty A] (I : Type*) [Fintype I] [DecidableEq I] {C : Set E}
    (hC : Convex ℝ C) (hc : IsCompact C) (K : A → Set E)
    (hsub : ∀ a, K a ⊆ C) (hk : ∀ a, IsClosed (K a)) (hcv : ∀ a, Convex ℝ (K a))
    {n : ℕ} (hn : ∀ p, (∑ a : A, if p ∈ K a then 1 else 0) ≤ n) :
    2 ^ Fintype.card I * (∑ x : I → A, if feasible K x then 1 else 0) ≤
      2 ^ Module.finrank ℝ E * (Fintype.card A + n) ^ Fintype.card I := by
  apply compressedBound K (pick := fun z ↦ pick (region C K z)) _ hn
  rintro x ⟨q, hq⟩
  cases isEmpty_or_nonempty I with
  | inl h => exact ⟨∅, by simp, fun _ _ i ↦ (h.false i).elim⟩
  | inr h =>
    have compact (z : I → Option A) : IsCompact (region C K z) := by
      apply hc.inter_right
      apply isClosed_iInter
      intro i
      cases z i with
      | none => exact isClosed_univ
      | some a => exact hk a
    let full := fun _ : I ↦ true
    have hasq : q ∈ region C K (seen full x) := by
      obtain ⟨i⟩ := h
      exact (mem_region ..).mpr ⟨hsub _ (hq i), fun j _ ↦ hq j⟩
    let p := pick (region C K (seen full x))
    obtain ⟨hp, hmin⟩ := pick_spec (compact _) ⟨q, hasq⟩
    obtain ⟨hpC, hall⟩ := (mem_region ..).mp hp
    have hpF (i : I) : p ∈ K (x i) := hall i rfl
    obtain ⟨s, hs, least⟩ := support hC (fun i ↦ K (x i)) (fun i ↦ hcv _) p hpF
      (fun v hv hv' ↦ hmin v ((mem_region ..).mpr ⟨hv, fun i _ ↦ hv' i⟩))
    refine ⟨s, hs, ?_⟩
    intro m hm
    have hasp : p ∈ region C K (seen m x) :=
      (mem_region ..).mpr ⟨hpC, fun i _ ↦ hpF i⟩
    let v := pick (region C K (seen m x))
    obtain ⟨hv, hvmin⟩ := pick_spec (compact _) ⟨p, hasp⟩
    obtain ⟨hvC, hvF⟩ := (mem_region ..).mp hv
    have eq : ‖v‖ = ‖p‖ :=
      le_antisymm (hvmin p hasp) (least v hvC (fun i hi ↦ hvF i (hm i hi)))
    have vp : v = p := by
      by_contra bad
      let _ : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
      have midpoint : midpoint ℝ v p ∈ region C K (seen m x) :=
        (mem_region ..).mpr ⟨hC.midpoint_mem hvC hpC,
          fun i hi ↦ (hcv _).midpoint_mem (hvF i hi) (hpF i)⟩
      have small := (norm_midpoint_lt_iff eq).mpr bad
      exact (hvmin _ midpoint).not_gt (by
        simpa only [midpoint_eq_smul_add, invOf_eq_inv, one_div] using small)
    show ∀ i, v ∈ K (x i)
    rw [vp]
    exact hpF

#print axioms convexBound

end Proofs.BeeKEM.Security.CommonPoint
