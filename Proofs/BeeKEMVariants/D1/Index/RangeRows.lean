module

public import Mathlib.Logic.Function.Basic
public import Mathlib.Data.Nat.Basic
public import Mathlib.Order.Basic

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.Range

abbrev Bank := Nat → Nat

def put (a : Bank) (i x : Nat) : Bank := Function.update a i x

@[simp] theorem put_here (a : Bank) (i x : Nat) : put a i x i = x :=
  Function.update_self _ _ _

theorem put_other {i j : Nat} (h : i ≠ j) (a : Bank) (x : Nat) :
    put a j x i = a i := Function.update_of_ne h _ _

def width (b : Nat) : Nat := (b + 1).log2 + 1

def base : Nat → Nat
  | 0 => 0
  | b + 1 => base b + width b

variable {i j b r k t n l u : Nat} {p starts logs tab : Bank}

theorem width_pos (b : Nat) : 0 < width b := Nat.zero_lt_succ _

theorem level_iff : k < width b ↔ 2 ^ k ≤ b + 1 := by
  rw [width, Nat.lt_succ_iff, Nat.le_log2 (Nat.succ_ne_zero b)]

theorem width_mono (h : i ≤ j) : width i ≤ width j := by
  have hk : (i + 1).log2 < width j :=
    level_iff.mpr ((Nat.log2_self_le (Nat.succ_ne_zero i)).trans (Nat.succ_le_succ h))
  exact hk

theorem base_step (i : Nat) : base (i + 1) = base i + width i := rfl

theorem base_strict {i j : Nat} (h : i < j) : base i < base j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [base_step]
    have := width_pos j
    by_cases e : i = j
    · subst i
      omega
    · have := ih (by omega)
      omega

theorem base_mono (h : i ≤ j) : base i ≤ base j := by
  rcases Nat.eq_or_lt_of_le h with h | h
  · rw [h]
  · exact (base_strict h).le

theorem base_ge (i : Nat) : i ≤ base i := by
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih =>
    rw [base_step]
    have := width_pos i
    omega

theorem slot_lt (h : i < b) (hk : k < width i) : base i + k < base b := by
  have := base_mono (Nat.succ_le_of_lt h)
  rw [base_step] at this
  omega

theorem slot_unique {h : Nat} (hi : k < width i) (hj : h < width j)
    (eq : base i + k = base j + h) : i = j ∧ k = h := by
  rcases Nat.lt_trichotomy i j with lt | e | gt
  · have := slot_lt lt hi
    omega
  · subst i
    omega
  · have := slot_lt gt hj
    omega

def Above (p : Bank) (l u t : Nat) : Prop := ∀ j, l < j → j ≤ u → t ≤ p j

theorem above_glue {a c d e : Nat} (ac : a ≤ c) (cd : c ≤ d) (de : d ≤ e) :
    Above p a d t ∧ Above p c e t ↔ Above p a e t := by
  constructor
  · rintro ⟨left, right⟩ j hj je
    by_cases h : j ≤ d
    · exact left j hj h
    · exact right j (by omega) je
  · intro both
    exact ⟨fun j hj jd ↦ both j hj (jd.trans de), fun j hj je ↦ both j (ac.trans_lt hj) je⟩

theorem above_glue_adj {a d e : Nat} (ad : a ≤ d) (de : d ≤ e) :
    Above p a d t ∧ Above p d e t ↔ Above p a e t :=
  above_glue ad (Nat.le_refl _) de

theorem above_last (h : l ≤ n) :
    Above p l (n + 1) t ↔ Above p l n t ∧ t ≤ p (n + 1) := by
  constructor
  · intro all
    exact ⟨fun j hj jn ↦ all j hj (by omega), all _ (by omega) (Nat.le_refl _)⟩
  · rintro ⟨pre, last⟩ j hj jn
    by_cases eq : j = n + 1
    · exact eq.symm ▸ last
    · exact pre j hj (by omega)

def Entry (p : Bank) (i k x : Nat) : Prop :=
  ∀ t, t ≤ x ↔ Above p (base (i + 1 - 2^k)) (base (i + 1)) t

def Rows (p tab : Bank) (b r : Nat) : Prop :=
  ∀ i k, i < b → k < width i → (i + 1 < b ∨ k ≤ r) → Entry p i k (tab (base i + k))

def Starts (starts : Bank) (b : Nat) : Prop := ∀ i, i < b → starts i = base i

def Logs (logs : Bank) (n : Nat) : Prop := ∀ i, i < n → logs i = (i + 1).log2

def advance (starts logs tab : Bank) (b r : Nat) : Bank :=
  if 0 < b ∧ r + 1 < logs (b - 1) + 1 then
    put tab (starts (b - 1) + (r + 1))
      (min (tab (starts (b - 1) + r)) (tab (starts (b - 1 - 2^r) + r)))
  else tab

theorem two_halves (h : r + 1 < width i) :
    r < width i ∧ i - 2^r < i ∧ r < width (i - 2^r) ∧ 2^r ≤ i := by
  have hi := level_iff.mp h
  rw [Nat.pow_succ] at hi
  have pos : 0 < 2^r := Nat.pow_pos (by decide)
  refine ⟨by omega, by omega, level_iff.mpr (by omega), by omega⟩

theorem entry_succ {x y : Nat} (h : r + 1 < width i)
    (hx : Entry p i r x) (hy : Entry p (i - 2^r) r y) :
    Entry p i (r + 1) (min x y) := by
  obtain ⟨_, _, _, le⟩ := two_halves h
  intro t
  rw [Nat.le_min, hx, hy, and_comm, Nat.pow_succ,
    show i - 2^r + 1 = i + 1 - 2^r by omega,
    show i + 1 - 2^r - 2^r = i + 1 - 2^r * 2 by omega]
  exact above_glue_adj (base_mono (by omega)) (base_mono (by omega))

theorem advance_inputs (rows : Rows p tab b r) (hb : 0 < b) (hk : r + 1 < width (b - 1)) :
    Entry p (b - 1) r (tab (base (b - 1) + r)) ∧
    Entry p (b - 1 - 2^r) r (tab (base (b - 1 - 2^r) + r)) ∧
    base (b - 1) + (r + 1) < base b ∧ base (b - 1 - 2^r) + r < base b := by
  obtain ⟨first, lt, second, _⟩ := two_halves hk
  exact ⟨rows _ _ (by omega) first (.inr (Nat.le_refl _)),
    rows _ _ (by omega) second (.inl (by omega)), slot_lt (by omega) hk,
    slot_lt (by omega) second⟩

theorem advance_rows (rows : Rows p tab b r) (hs : Starts starts b) (hl : Logs logs n)
    (cap : b ≤ n) : Rows p (advance starts logs tab b r) b (r + 1) := by
  intro i k hi hk ready
  have hb : 0 < b := by omega
  unfold advance
  rw [hl _ (by omega), ← width]
  split
  · rename_i cond
    obtain ⟨first, second, _, _⟩ := advance_inputs rows hb cond.2
    have hle : b - 1 - 2^r < b := Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by omega)
    rw [hs (b - 1) (by omega), hs _ hle]
    by_cases eq : base i + k = base (b - 1) + (r + 1)
    · obtain ⟨rfl, rfl⟩ := slot_unique hk cond.2 eq
      rw [put_here]
      exact entry_succ cond.2 first second
    · rw [put_other eq]
      apply rows i k hi hk
      by_cases e : i = b - 1
      · subst i
        omega
      · omega
  · rename_i cond
    apply rows i k hi hk
    by_cases e : i = b - 1
    · subst i
      omega
    · omega

theorem close_rows {x : Nat} (rows : Rows p tab b (width b))
    (h : ∀ t, t ≤ x ↔ Above p (base b) (base (b + 1)) t) :
    Rows p (put tab (base b) x) (b + 1) 0 := by
  intro i k hi hk ready
  by_cases eq : i = b
  · subst i
    have ez : k = 0 := by omega
    subst k
    simpa [Entry] using h
  · have lt : i < b := by omega
    rw [put_other (slot_lt lt hk).ne]
    exact rows _ _ lt hk (.inr (hk.le.trans (width_mono lt.le)))

def interior (starts logs tab : Bank) (i f t : Nat) : Bool :=
  if i + 1 < f then
    let k := logs (f - i - 2)
    decide (t ≤ min (tab (starts (i + 2^k) + k)) (tab (starts (f - 1) + k)))
  else true

theorem cover {f : Nat} (gap : i + 1 < f) (eq : k = (f - i - 1).log2) :
    i + 2^k < f ∧ k < width (i + 2^k) ∧ k < width (f - 1) ∧
    i + 1 ≤ f - 2^k ∧ f - 2^k ≤ i + 2^k + 1 := by
  have lohi := (Nat.log2_eq_iff (show f - i - 1 ≠ 0 by omega)).mp eq.symm
  rw [Nat.pow_succ] at lohi
  exact ⟨by omega, level_iff.mpr (by omega), level_iff.mpr (by omega), by omega, by omega⟩

theorem interior_spec {f : Nat} (rows : Rows p tab b r)
    (hs : Starts starts b) (hl : Logs logs n) (cap : b ≤ n) (hf : f < b) (hi : i < f) :
    interior starts logs tab i f t = true ↔ Above p (base (i + 1)) (base f) t := by
  unfold interior
  split
  · rename_i gap
    let k := logs (f - i - 2)
    have eq : k = (f - i - 1).log2 := by
      rw [show k = _ from hl _ (by omega), show f - i - 2 + 1 = f - i - 1 by omega]
    obtain ⟨lt, left, right, lo, overlap⟩ := cover gap eq
    change decide (t ≤ min (tab (starts (i + 2^k) + k)) (tab (starts (f - 1) + k))) = true ↔ _
    rw [decide_eq_true_eq, Nat.le_min, hs _ (by omega), hs _ (by omega),
      rows _ _ (by omega) left (.inl (by omega)) t,
      rows _ _ (by omega) right (.inl (by omega)) t,
      show i + 2^k + 1 - 2^k = i + 1 by omega, show f - 1 + 1 = f by omega]
    exact above_glue (base_mono lo) (base_mono overlap) (base_mono lt)
  · have eq : i + 1 = f := by omega
    rw [eq]
    exact iff_of_true rfl fun j hj je ↦ False.elim (by omega)

end Proofs.BeeKEM.Variants.C1.Range
