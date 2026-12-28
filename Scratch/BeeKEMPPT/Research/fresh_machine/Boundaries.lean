import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Ring

namespace BeeKEM.Boundaries

open Finset
open scoped Classical BigOperators

variable {α β X ι : Type}

abbrev Transcript (α β : Type) := List (α × β)

variable (inside : Transcript α β → α) (outside : Transcript α β → β)

def run : ℕ → Transcript α β
  | 0 => []
  | n + 1 =>
    let t := run n
    (inside t, outside t) :: t

def checkIn : Transcript α β → Prop
  | [] => True
  | (a, _) :: t => a = inside t ∧ checkIn t

def checkOut : Transcript α β → Prop
  | [] => True
  | (_, b) :: t => b = outside t ∧ checkOut t

theorem consistent (n : ℕ) :
    (run inside outside n).length = n ∧ checkIn inside (run inside outside n) ∧
      checkOut outside (run inside outside n) := by
  induction n with
  | zero => exact ⟨rfl, trivial, trivial⟩
  | succ n ih => simp [run, checkIn, checkOut, ih.1, ih.2.1, ih.2.2]

theorem replay (t : Transcript α β) (hi : checkIn inside t) (ho : checkOut outside t) :
    t = run inside outside t.length := by
  induction t with
  | nil => rfl
  | cons p t ih =>
    obtain ⟨a, b⟩ := p
    change a = inside t ∧ checkIn inside t at hi
    change b = outside t ∧ checkOut outside t at ho
    rw [List.length_cons, run]
    dsimp only
    rw [← ih hi.2 ho.2, hi.1, ho.1]

noncomputable section

def keep (n : ℕ) (I : Finset (Transcript α β)) :=
  I.filter fun t ↦ t.length = n ∧ checkIn inside t

def eval (L : Finset (Transcript α β)) (z : Transcript α β → ℝ)
    (t : Transcript α β) : ℝ :=
  if t ∈ L ∧ checkOut outside t then z t else 0

def covered (n : ℕ) (I L : Finset (Transcript α β)) (z : Transcript α β → ℝ) : ℝ :=
  let t := run inside outside n
  if t ∈ I ∧ t ∈ L then z t else 0

theorem exact (n : ℕ) (I L : Finset (Transcript α β)) (z : Transcript α β → ℝ) :
    covered inside outside n I L z =
      ∑ t ∈ keep inside n I, eval outside L z t := by
  let r := run inside outside n
  have hr := consistent inside outside n
  by_cases h : r ∈ I
  · have hm : r ∈ keep inside n I := mem_filter.mpr ⟨h, hr.1, hr.2.1⟩
    rw [sum_eq_single_of_mem r hm]
    · simp [covered, eval, r] at h ⊢
      simp [h, hr.2.2]
    intro t ht ne
    obtain ⟨_, hn, hi⟩ := mem_filter.mp ht
    have no : ¬ checkOut outside t := fun ho ↦ ne ((replay inside outside t hi ho).trans
      (congrArg (run inside outside) hn))
    simp [eval, no]
  have fail : run inside outside n ∉ I := h
  rw [show covered inside outside n I L z = 0 by simp [covered, fail]]
  symm
  refine sum_eq_zero fun t ht ↦ ?_
  obtain ⟨mem, hn, hi⟩ := mem_filter.mp ht
  have no : ¬ checkOut outside t := by
    intro ho
    apply fail
    rwa [← hn, ← replay inside outside t hi ho]
  simp [eval, no]

variable [Fintype X]

def overlap (S : Finset ι) (f g : X → ι → ℝ) : ℝ :=
  (𝔼 x, 𝔼 y, ∑ t ∈ S, f x t * (f y t - g y t)) -
  (𝔼 x, 𝔼 y, ∑ t ∈ S, g x t * (f y t - g y t))

theorem overlap_sq (S : Finset ι) (f g : X → ι → ℝ) :
    overlap S f g = ∑ t ∈ S, (𝔼 x, (f x t - g x t)) ^ 2 := by
  simp only [overlap, ← expect_sub_distrib, ← sum_sub_distrib, ← sub_mul, expect_sum_comm,
    sq, Fintype.expect_mul_expect]

theorem projected (S D : Finset ι) (f g : X → ι → ℝ) (h : D ⊆ S) :
    ((𝔼 x, ∑ t ∈ D, f x t) - (𝔼 x, ∑ t ∈ D, g x t)) ^ 2 ≤
      (D.card : ℝ) * overlap S f g := by
  rw [overlap_sq, ← expect_sub_distrib]
  simp only [← sum_sub_distrib, expect_sum_comm]
  have cs := sum_mul_sq_le_sq_mul_sq D (fun _ ↦ (1 : ℝ))
    (fun t ↦ 𝔼 x, (f x t - g x t))
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at cs
  exact cs.trans (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg h fun _ _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _))

theorem shared (n : ℕ) (I S : Finset (Transcript α β))
    (h : I ⊆ S) (b c : X → Transcript α β → β)
    (L M : X → Finset (Transcript α β)) (z w : X → Transcript α β → ℝ) :
    ((𝔼 x, covered inside (b x) n I (L x) (z x)) -
     (𝔼 x, covered inside (c x) n I (M x) (w x))) ^ 2 ≤
      (I.card : ℝ) * overlap S (fun x ↦ eval (b x) (L x) (z x))
        (fun x ↦ eval (c x) (M x) (w x)) := by
  simp only [exact]
  have sub : keep inside n I ⊆ I := filter_subset _ _
  apply le_trans (projected S _ _ _ (Subset.trans sub h))
  refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card sub)) ?_
  rw [overlap_sq]
  exact sum_nonneg fun _ _ ↦ sq_nonneg _

theorem masked (S : Finset ι) (f g : X → ι → ℝ) (p : ι → Prop) :
    (∑ t ∈ S, ((𝔼 x, if p t then f x t else 0) -
      (𝔼 x, if p t then g x t else 0)) ^ 2) ≤ overlap S f g := by
  rw [overlap_sq]
  refine sum_le_sum fun t _ ↦ ?_
  by_cases ht : p t
  · simp [ht, expect_sub_distrib]
  simp [ht, sq_nonneg]

theorem independent (g : X → ℝ) (ℓ : ℕ) :
    (𝔼 v : Fin ℓ → X, ∏ j, g (v j)) = (𝔼 x, g x) ^ ℓ := by
  simp only [Fintype.expect_eq_sum_div_card, Fintype.card_fun, Fintype.card_fin,
    Nat.cast_pow, div_pow, sum_pow', Fintype.piFinset_univ]

theorem missed [Nonempty X] (e : X → Prop) (ℓ : ℕ) :
    (𝔼 v : Fin ℓ → X, if ∀ j, ¬e (v j) then (1 : ℝ) else 0) =
      (1 - (𝔼 x, if e x then (1 : ℝ) else 0)) ^ ℓ := by
  let f (x : X) : ℝ := if e x then 1 else 0
  have eq (v : Fin ℓ → X) :
      (if ∀ j, ¬e (v j) then (1 : ℝ) else 0) = ∏ j, (1 - f (v j)) := by
    by_cases h : ∀ j, ¬e (v j)
    · simp [f, h]
    have ex : ∃ j, e (v j) := by simpa using h
    obtain ⟨j,hj⟩ := ex
    rw [ite_eq_right h, prod_eq_zero (mem_univ j) (by simp [f, hj])]
  simp_rw [eq]
  rw [independent (fun x ↦ 1 - f x) ℓ, expect_sub_distrib, expect_const univ_nonempty]

theorem repeat_bound (p q : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (k : ℕ) :
    |(1 - p)^k - (1 - q)^k| ≤ |p - q| * k := by
  have hs : max |1 - p| |1 - q| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr hp'), abs_of_nonneg (sub_nonneg.mpr hq')]
    exact max_le (sub_le_self _ hp) (sub_le_self _ hq)
  apply (abs_pow_sub_pow_le (1 - p) (1 - q) k).trans
  rw [sub_sub_sub_cancel_left, abs_sub_comm q p]
  exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _))
    (pow_le_one₀ ((abs_nonneg _).trans (le_max_left _ _)) hs)

theorem replace [Nonempty X] (p q : X → ι → ℝ) (t : X → ι) (w : X → ℝ)
    (S : Finset ι) (k : ℕ) (hw : ∀ x, |w x| ≤ 1) (ht : ∀ x, t x ∈ S)
    (hp : ∀ x, 0 ≤ p x (t x) ∧ p x (t x) ≤ 1)
    (hq : ∀ x, 0 ≤ q x (t x) ∧ q x (t x) ≤ 1) :
    (𝔼 x, w x * ((1 - p x (t x))^k - (1 - q x (t x))^k)) ^ 2 ≤
      (k : ℝ)^2 * 𝔼 x, ∑ i ∈ S, (p x i - q x i)^2 := by
  let d (x : X) := (1 - p x (t x))^k - (1 - q x (t x))^k
  have h (x : X) : d x ^ 2 ≤ (k : ℝ)^2 * ∑ i ∈ S, (p x i - q x i)^2 := by
    have a : |d x| ≤ |p x (t x) - q x (t x)| * k :=
      repeat_bound _ _ (hp x).1 (hp x).2 (hq x).1 (hq x).2 k
    have sq := pow_le_pow_left₀ (abs_nonneg _) a 2
    rw [sq_abs, mul_pow, sq_abs, mul_comm] at sq
    refine sq.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    exact single_le_sum (f := fun i ↦ (p x i - q x i)^2)
      (fun _ _ ↦ sq_nonneg _) (ht x)
  have one : (𝔼 x, w x ^ 2) ≤ 1 := by
    calc
      _ ≤ 𝔼 _x : X, (1 : ℝ) := by
        refine expect_le_expect fun x _ ↦ ?_
        simpa using pow_le_pow_left₀ (abs_nonneg _) (hw x) 2
      _ = _ := expect_const univ_nonempty _
  apply (expect_mul_sq_le_sq_mul_sq univ w d).trans
  rw [mul_expect univ _ ((k : ℝ)^2)]
  exact (mul_le_of_le_one_left (expect_nonneg (fun _ _ ↦ sq_nonneg _)) one).trans
    (expect_le_expect (fun x _ ↦ h x))

def relay (L : Finset (Transcript α β)) (out : Transcript α β → ι) : Finset ι :=
  (L.filter (checkOut outside)).image out

theorem relay_contains (n : ℕ) (L : Finset (Transcript α β)) (out : Transcript α β → ι)
    (hit : run inside outside n ∈ L) :
    out (run inside outside n) ∈ relay outside L out :=
  mem_image.mpr ⟨_, mem_filter.mpr ⟨hit, (consistent inside outside n).2.2⟩, rfl⟩

theorem relay_size (L : Finset (Transcript α β)) (out : Transcript α β → ι) :
    (relay outside L out).card ≤ L.card :=
  card_image_le.trans (card_le_card (filter_subset _ _))

theorem pilot (n : ℕ) (b : ι → Transcript α β → β)
    (L : ι → Finset (Transcript α β)) (t : Transcript α β)
    (ht : t.length = n) (hi : checkIn inside t) :
    (∃ j, t ∈ L j ∧ t = run inside (b j) n) ↔
    (∃ j, t ∈ L j ∧ checkOut (b j) t) := by
  constructor
  · rintro ⟨j, mem, eq⟩
    exact ⟨j, mem, eq.symm ▸ (consistent inside (b j) n).2.2⟩
  rintro ⟨j, mem, ok⟩
  exact ⟨j, mem, (replay inside (b j) t hi ok).trans (congrArg _ ht)⟩

theorem parts (a c z : ℝ) :
    z = z * c + z * (1 - c) * a + z * (1 - c) * (1 - a) := by
  ring

def weight (event : Prop) (p : ℝ) (k : ℕ) : ℝ := if event then (1 - p)^k else 1

theorem weight_range (event : Prop) (p : ℝ) (k : ℕ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    0 ≤ weight event p k ∧ weight event p k ≤ 1 := by
  by_cases h : event
  · rw [weight, ite_eq_left h]
    exact ⟨pow_nonneg (sub_nonneg.mpr hp') _, pow_le_one₀ (sub_nonneg.mpr hp')
      (sub_le_self _ hp)⟩
  simp [weight, h]

theorem atypical (A C : Prop) {p q v δ : ℝ} (k : ℕ)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : q ≤ v) (hv : 0 ≤ v) (hv' : v ≤ 1)
    (good : ¬ (¬ A ∨ (p < δ ∧ (¬ C ∨ q < δ)))) :
    weight A p k * weight C v k ≤ (1 - δ)^k := by
  have ha := (weight_range A p k hp hp')
  have hc := (weight_range C v k hv hv')
  have hit : A := by by_contra h; exact good (.inl h)
  rcases le_or_gt δ p with h | h
  · apply (mul_le_of_le_one_right ha.1 hc.2).trans
    rw [weight, ite_eq_left hit]
    exact pow_le_pow_left₀ (sub_nonneg.mpr hp') (sub_le_sub_left h _) k
  have hit' : C := by by_contra e; exact good (.inr ⟨h, .inl e⟩)
  have big : δ ≤ q := le_of_not_gt fun e ↦ good (.inr ⟨h, .inr e⟩)
  apply (mul_le_of_le_one_left hc.1 ha.2).trans
  rw [weight, ite_eq_left hit']
  exact pow_le_pow_left₀ (sub_nonneg.mpr hv') (sub_le_sub_left (big.trans hq) _) k

theorem drop_rare (S : Finset ι) (p q : ι → ℝ) {δ γ : ℝ}
    (hδ : 0 ≤ δ) (hγ : 0 < γ) (hp : ∀ i ∈ S, 0 ≤ p i)
    (hs : ∑ i ∈ S, p i ≤ 1) :
    (∑ i ∈ S with γ ≤ p i ∧ q i < δ, q i) ≤ δ / γ := by
  have hh : 0 ≤ δ / γ := div_nonneg hδ hγ.le
  rw [sum_filter]
  calc
    _ ≤ ∑ i ∈ S, δ / γ * p i := by
      refine sum_le_sum fun i hi ↦ ?_
      split
      · rename_i h
        exact h.2.le.trans ((div_mul_cancel₀ δ hγ.ne').symm.le.trans
          (mul_le_mul_of_nonneg_left h.1 hh))
      exact mul_nonneg hh (hp i hi)
    _ ≤ _ := by rw [← mul_sum]; exact mul_le_of_le_one_right hh hs

end

def visible (L : Finset (Transcript α β)) (s : Transcript α β) : Prop :=
  ∃ t ∈ L, ∃ u, u ++ s = t

theorem previous {L : Finset (Transcript α β)} {s : Transcript α β}
    {p : α × β} (h : visible L (p :: s)) : visible L s := by
  obtain ⟨t,ht,u,rfl⟩ := h
  exact ⟨_,ht,u ++ [p],by simp⟩

noncomputable def token (L : Finset (Transcript α β)) (s : Transcript α β)
    (a : α) : Option α :=
  if ∃ b, visible L ((a,b) :: s) then some a else none

theorem same_path (other : Transcript α β → α) (n : ℕ) (L : Finset (Transcript α β))
    (agree : ∀ j < n, let s := run inside outside j
      visible L s → token L s (inside s) = token L s (other s)) :
    run inside outside n = run other outside n ∨
      ¬visible L (run inside outside n) ∧ ¬visible L (run other outside n) := by
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
    rcases ih (fun j hj ↦ agree j (Nat.lt_succ_of_lt hj)) with h|h
    · let s := run inside outside n
      rw [run, run, ← h]
      by_cases live : visible L s
      · have eq : token L s (inside s) = token L s (other s) :=
          agree n (Nat.lt_succ_self _) live
        unfold token at eq
        split at eq <;> rename_i left <;> split at eq <;> rename_i right
        · change (inside s, outside s) :: s = (other s, outside s) :: s ∨ _
          exact Or.inl (by rw [Option.some.inj eq])
        · contradiction
        · contradiction
        exact Or.inr ⟨fun v ↦ left ⟨_,v⟩,fun v ↦ right ⟨_,v⟩⟩
      exact Or.inr ⟨fun v ↦ live (previous v),fun v ↦ live (previous v)⟩
    exact Or.inr ⟨fun v ↦ h.1 (previous v),fun v ↦ h.2 (previous v)⟩

theorem same_score (other : Transcript α β → α) (n : ℕ) (L : Finset (Transcript α β))
    (agree : ∀ j < n, let s := run inside outside j
      visible L s → token L s (inside s) = token L s (other s)) :
    run inside outside n ∈ L ↔ run other outside n ∈ L := by
  rcases same_path inside outside other n L agree with h|h
  · rw [h]
  exact iff_of_false (fun m ↦ h.1 ⟨_,m,[],rfl⟩) (fun m ↦ h.2 ⟨_,m,[],rfl⟩)

end BeeKEM.Boundaries
