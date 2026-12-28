import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

namespace BeeKEMResearch.PrefixBudget

noncomputable section
open scoped Classical
open Finset

variable {α : Type}

def block (s : Finset (ℕ → α)) (x : ℕ → α) (i : ℕ) :=
  s.filter fun w ↦ ∀ j < i, w j = x j

def child (r : Finset (ℕ → α)) (i : ℕ) (a : α) :=
  r.filter fun w ↦ w i = a

theorem step (s : Finset (ℕ → α)) (x : ℕ → α) (i : ℕ) :
    block s x (i + 1) = child (block s x i) i (x i) := by
  ext w
  simp only [block, child, mem_filter]
  constructor
  · rintro ⟨hw, ha⟩
    exact ⟨⟨hw, fun j hj ↦ ha j (by omega)⟩, ha i (by omega)⟩
  · rintro ⟨⟨hw, ha⟩, he⟩
    refine ⟨hw, fun j hj ↦ ?_⟩
    rcases (Nat.le_of_lt_succ hj).eq_or_lt with h | h
    · exact h.symm ▸ he
    · exact ha j h

def price (n : ℕ) := if n = 0 then 0 else Nat.log 2 n + 1

theorem price_mono {m n : ℕ} (h : m ≤ n) : price m ≤ price n := by
  by_cases hm : m = 0
  · simp [price, hm]
  · have hn : n ≠ 0 := by omega
    simp only [price, ite_eq_right hm, ite_eq_right hn]
    exact Nat.add_le_add_right (Nat.log_mono_right h) 1

theorem price_step {m n : ℕ} (h : 2 * m ≤ n) (hn : n ≠ 0) :
    1 + price m ≤ price n := by
  by_cases hm : m = 0
  · simp [price, hm, hn]
  · have ha := Nat.log_mono_right (b := 2) h
    rw [Nat.mul_comm, Nat.log_mul_base Nat.one_lt_two hm] at ha
    simp only [price, ite_eq_right hm, ite_eq_right hn]
    omega

variable [Inhabited α]

def guess (r : Finset (ℕ → α)) (i : ℕ) : α :=
  if h : ∃ a : α, r.card < 2 * (child r i a).card then h.choose else default

theorem half (r : Finset (ℕ → α)) (i : ℕ) (a : α) (h : guess r i ≠ a) :
    2 * (child r i a).card ≤ r.card := by
  by_contra! ha
  have hex : ∃ b : α, r.card < 2 * (child r i b).card := ⟨a, ha⟩
  have hg : r.card < 2 * (child r i (guess r i)).card := by
    rw [guess, dite_eq_left hex]
    exact hex.choose_spec
  have hd : Disjoint (child r i (guess r i)) (child r i a) := by
    refine disjoint_left.mpr fun w hw hw' ↦ ?_
    exact h ((mem_filter.mp hw).2.symm.trans (mem_filter.mp hw').2)
  have hu : child r i (guess r i) ∪ child r i a ⊆ r :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  have ht := card_le_card hu
  rw [card_union_of_disjoint hd] at ht
  omega

def cost (s : Finset (ℕ → α)) (x : ℕ → α) (i : ℕ) :=
  if (block s x i).Nonempty ∧ guess (block s x i) i ≠ x i then 1 else 0

theorem charge (s : Finset (ℕ → α)) (x : ℕ → α) (i : ℕ) :
    cost s x i + price (block s x (i+1)).card ≤ price (block s x i).card := by
  rw [cost, step]
  split
  next h => exact price_step (half _ _ _ h.2) (card_pos.mpr h.1).ne'
  next =>
    rw [zero_add]
    exact price_mono (card_le_card (filter_subset _ _))

theorem cost_le (s : Finset (ℕ → α)) (x : ℕ → α) (n : ℕ) :
    (∑ i ∈ range n, cost s x i) + price (block s x n).card ≤ price s.card := by
  induction n with
  | zero => simp [block]
  | succ n ih =>
    rw [sum_range_succ, add_assoc]
    exact le_trans (Nat.add_le_add_left (charge s x n) _) ih

def fill (s : Finset (ℕ → α)) (x : ℕ → α) (i : ℕ) :=
  Function.update x i (guess (block s x i) i)

def dropAt (x : ℕ → α) (i : ℕ) := Function.update x i default

theorem fill_fiber (s : Finset (ℕ → α)) (x w : ℕ → α) (i : ℕ) :
    fill s x i = w ↔ fill s w i = w ∧ dropAt x i = dropAt w i := by
  constructor
  · rintro rfl
    have h : block s (fill s x i) i = block s x i := by
      ext y
      simp only [block, mem_filter]
      refine and_congr_right fun _ ↦ forall_congr' fun j ↦ forall_congr' fun hj ↦ ?_
      simp [fill, Function.update_of_ne hj.ne]
    constructor
    · rw [fill, h]
      simp [fill]
    · simp [dropAt, fill]
  · rintro ⟨hw, hd⟩
    have he (j : ℕ) (hj : j ≠ i) : x j = w j := by
      simpa [dropAt, Function.update_of_ne hj] using congrFun hd j
    have h : block s x i = block s w i := by
      ext y
      simp only [block, mem_filter]
      refine and_congr_right fun _ ↦ forall_congr' fun j ↦ forall_congr' fun hj ↦ ?_
      rw [he j hj.ne]
    apply Eq.trans _ hw
    rw [fill, fill, h]
    funext j
    by_cases hi : j = i
    · simp [hi]
    · simp [Function.update_of_ne hi, he j hi]

def value (s : Finset (ℕ → α)) (f : (ℕ → α) → ℕ → ℝ) (x : ℕ → α) (i : ℕ) :=
  if x ∈ s then f x i else 0

theorem sparse (s : Finset (ℕ → α)) (f : (ℕ → α) → ℕ → ℝ) (x : ℕ → α) (i : ℕ) :
    value s f (fill s x i) i =
       ∑ w ∈ s, if fill s w i = w ∧ dropAt x i = dropAt w i then f w i else 0 := by
  simp_rw [← fill_fiber]
  simp [value]

structure Replay (x : ℕ → α) where
  path : ℕ → α → ℕ → α
  early : ∀ i a j, j < i → path i a j = x j
  letter : ∀ i a, path i a i = a
  full : ∀ i, path i (x i) = x

def predicted {x : ℕ → α} (r : Replay x) (s : Finset (ℕ → α)) (i : ℕ) :=
  r.path i (guess (block s x i) i)

theorem branch_iff {x : ℕ → α} (r : Replay x) (s : Finset (ℕ → α))
    (i : ℕ) (w : ℕ → α) :
    predicted r s i = w ↔ guess (block s w i) i = w i ∧ r.path i (w i) = w := by
  have hp (a : α) : block s (r.path i a) i = block s x i := by
    ext y
    simp only [block, mem_filter]
    refine and_congr_right fun _ ↦ forall_congr' fun j ↦ forall_congr' fun hj ↦ ?_
    rw [r.early i a j hj]
  rw [predicted]
  constructor
  · rintro rfl
    rw [r.letter, hp]
    exact ⟨rfl, rfl⟩
  · rintro ⟨ha, hw⟩
    have he := hp (w i)
    rw [hw] at he
    rw [← he, ha, hw]

theorem branches {x : ℕ → α} (r : Replay x) (s : Finset (ℕ → α))
    (f : (ℕ → α) → ℕ → ℝ) (i : ℕ) :
    value s f (predicted r s i) i =
       ∑ w ∈ s, if guess (block s w i) i = w i ∧ r.path i (w i) = w
          then f w i else 0 := by
  simp_rw [← branch_iff]
  simp [value]

theorem point (s : Finset (ℕ → α)) (f : (ℕ → α) → ℕ → ℝ)
    (hf : ∀ w ∈ s, ∀ i, |f w i| ≤ 1) {x : ℕ → α} (r : Replay x) (i : ℕ) :
    |value s f x i - value s f (predicted r s i) i| ≤ 2 * (cost s x i : ℝ) := by
  have hv (w : ℕ → α) : |value s f w i| ≤ 1 := by
    by_cases h : w ∈ s
    · simpa [value, h] using hf w h i
    · simp [value, h]
  rw [cost]
  split
  next =>
    simp only [Nat.cast_one, mul_one]
    exact (abs_sub _ _).trans (by linarith [hv x, hv (predicted r s i)])
  next h =>
    by_cases he : guess (block s x i) i = x i
    · simp [predicted, he, r.full]
    · have hem : ¬ (block s x i).Nonempty := fun hne ↦ h ⟨hne, he⟩
      have hx : x ∉ s := fun hx ↦ hem ⟨x, mem_filter.mpr ⟨hx, by simp⟩⟩
      have hy : predicted r s i ∉ s := by
        intro hy
        exact hem ⟨predicted r s i, mem_filter.mpr ⟨hy, fun j hj ↦
          r.early i _ j hj⟩⟩
      simp [value, hx, hy]

theorem budget (s : Finset (ℕ → α)) (f : (ℕ → α) → ℕ → ℝ)
    (hf : ∀ w ∈ s, ∀ i, |f w i| ≤ 1) {x : ℕ → α} (r : Replay x) (n : ℕ) :
    (∑ i ∈ range n, |value s f x i - value s f (predicted r s i) i|) ≤
      2 * (price s.card : ℝ) := by
  refine (sum_le_sum (fun i _ ↦ point s f hf r i)).trans ?_
  rw [← mul_sum, ← Nat.cast_sum]
  have h := cost_le s x n
  have h' : (∑ i ∈ range n, cost s x i) ≤ price s.card :=
    (Nat.le_add_right _ _).trans h
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h') (by norm_num)

variable {Ω : Type} [Fintype Ω]

theorem adaptive (s : Finset (ℕ → α)) (n : ℕ) (d : Ω → ℝ)
    {x : Ω → ℕ → α} (r : ∀ o, Replay (x o)) (f : Ω → (ℕ → α) → ℕ → ℝ)
    (hf : ∀ o w, w ∈ s → ∀ i, |f o w i| ≤ 1) (err : ℝ) (he : 0 ≤ err)
    (h : ∀ i ∈ range n, ∀ w ∈ s,
      |∑ o, d o * (if (r o).path i (w i) = w then f o w i else 0)| ≤ err) :
    |∑ o, d o * ∑ i ∈ range n, value s (f o) (x o) i| ≤
      (∑ o, |d o|) * (2 * (price s.card : ℝ)) + n * ((s.card : ℝ) * err) := by
  let y (o : Ω) (i : ℕ) := value s (f o) (predicted (r o) s i) i
  have hy (i : ℕ) (hi : i ∈ range n) :
      |∑ o, d o * y o i| ≤ (s.card : ℝ) * err := by
    simp only [y, branches, mul_sum]
    rw [sum_comm]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hw (w : ℕ → α) (hw : w ∈ s) :
        |∑ o, d o * (if guess (block s w i) i = w i ∧ (r o).path i (w i) = w
         then f o w i else 0)| ≤ err := by
      by_cases ha : guess (block s w i) i = w i
      · simpa only [ha, true_and] using h i hi w hw
      · simpa [ha] using he
    simpa using sum_le_sum hw
  have hb : |∑ o, d o * ∑ i ∈ range n, y o i| ≤ n * ((s.card : ℝ) * err) := by
    simp only [mul_sum]
    rw [sum_comm]
    exact (abs_sum_le_sum_abs _ _).trans (by simpa using sum_le_sum hy)
  have hd : |(∑ o, d o * ∑ i ∈ range n, value s (f o) (x o) i) -
      ∑ o, d o * ∑ i ∈ range n, y o i| ≤
      (∑ o, |d o|) * (2 * (price s.card : ℝ)) := by
    rw [← sum_sub_distrib, sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun o _ ↦ ?_)
    rw [← mul_sub, ← sum_sub_distrib, abs_mul]
    exact mul_le_mul_of_nonneg_left
      ((abs_sum_le_sum_abs _ _).trans (budget s (f o) (hf o) (r o) n)) (abs_nonneg _)
  simpa using (abs_add_le _ _).trans (add_le_add hd hb)

def fixed (x : ℕ → α) : Replay x where
  path := Function.update x
  early := fun _ _ _ hj ↦ Function.update_of_ne hj.ne _ _
  letter := fun _ _ ↦ Function.update_self _ _ _
  full := fun _ ↦ Function.update_eq_self _ _

theorem drop_iff (x w : ℕ → α) (i : ℕ) :
    (fixed x).path i (w i) = w ↔ dropAt x i = dropAt w i := by
  change Function.update x i (w i) = w ↔ _
  constructor
  · intro h
    have hu := congrArg (fun a ↦ Function.update a i (default : α)) h
    simpa [dropAt] using hu
  · intro h
    have hu := congrArg (fun a ↦ Function.update a i (w i)) h
    simpa [dropAt] using hu

theorem compare (s : Finset (ℕ → α)) (n : ℕ) (d : Ω → ℝ)
    (x : Ω → ℕ → α) (f : Ω → (ℕ → α) → ℕ → ℝ)
    (hf : ∀ o w, w ∈ s → ∀ i, |f o w i| ≤ 1) (err : ℝ) (he : 0 ≤ err)
    (h : ∀ i ∈ range n, ∀ w ∈ s,
      |∑ o, d o * (if dropAt (x o) i = dropAt w i then f o w i else 0)| ≤ err) :
    |∑ o, d o * ∑ i ∈ range n, value s (f o) (x o) i| ≤
      (∑ o, |d o|) * (2 * (price s.card : ℝ)) + n * ((s.card : ℝ) * err) := by
  apply adaptive s n d (fun o ↦ fixed (x o)) f hf err he
  simpa only [drop_iff] using h

end
end BeeKEMResearch.PrefixBudget

#print axioms BeeKEMResearch.PrefixBudget.sparse
#print axioms BeeKEMResearch.PrefixBudget.budget
#print axioms BeeKEMResearch.PrefixBudget.compare

#print axioms BeeKEMResearch.PrefixBudget.branches
#print axioms BeeKEMResearch.PrefixBudget.adaptive
