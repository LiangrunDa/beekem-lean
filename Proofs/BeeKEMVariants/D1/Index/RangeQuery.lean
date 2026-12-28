module

public import Proofs.BeeKEMVariants.D1.Index.RangeIndex

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.Range.Index

def fullCheck (s : Index) (i t : Nat) : Bool :=
  if i + 1 < s.b then
    interior s.starts s.logs s.tab i (s.b - 1) t && decide (t ≤ s.mins (s.b - 1))
  else true

def tailCheck (s : Index) (t : Nat) : Bool :=
  if s.r = 0 then true else decide (t ≤ s.mins s.b)

def ask (s : Index) (t : Nat) : Bool :=
  if t = 0 then true
  else if s.n < t then false
  else
    let i := s.owner (t - 1)
    (s.masks i).testBit (t - 1 - s.starts i) &&
      (if i = s.b then true else fullCheck s i t && tailCheck s t)

variable {s : Index} {p q : Bank} {i j t n l u x : Nat}

theorem fullCheck_spec (h : Good p s) (hi : i < s.b) :
    fullCheck s i t = true ↔ Above p (base (i + 1)) (base s.b) t := by
  unfold fullCheck
  split
  · rename_i gap
    have endEq : base (s.b - 1) + width (s.b - 1) = base s.b := by
      rw [← base_step, Nat.sub_add_cancel (by omega)]
    rw [Bool.and_eq_true, interior_spec h.rows h.starts h.logs h.cap (by omega) (by omega),
      decide_eq_true_eq, (h.filled _ (by omega)).2.1, endEq]
    exact above_glue_adj (base_mono (by omega)) (base_mono (by omega))
  · rw [show i + 1 = s.b by omega]
    exact iff_of_true rfl fun _ _ _ ↦ False.elim (by omega)

theorem tailCheck_spec (h : Good p s) :
    tailCheck s t = true ↔ Above p (base s.b) s.n t := by
  have count := h.count
  unfold tailCheck
  split
  · exact iff_of_true rfl fun _ _ _ ↦ False.elim (by omega)
  · rw [decide_eq_true_eq, (h.current (by omega)).2.1, count]

theorem Valid.location (h : Valid p s) (pos : 0 < t) (cap : t ≤ s.n)
    (eq : i = s.owner (t - 1)) :
    base i < t ∧ t ≤ base (i + 1) ∧ i ≤ s.b ∧ i < s.n := by
  have loc := h.owner (t - 1) (by omega)
  rw [← eq] at loc
  have le : i ≤ s.b := by
    have count := h.count
    have room := h.room
    by_contra bad
    have huge := base_mono (show s.b + 1 ≤ i by omega)
    rw [base_step] at huge
    omega
  have := base_ge i
  omega

theorem mask_spec {c : Nat} (slice : Slice p s i c)
    (lo : base i < t) (up : t ≤ base i + c) :
    (s.masks i).testBit (t - 1 - s.starts i) = true ↔ Above p t (base i + c) t := by
  rw [slice.1, slice.2.2 _ (by omega), show base i + (t - 1 - base i) + 1 = t by omega]

theorem ask_spec (h : Valid p s) (t : Nat) :
    ask s t = true ↔ t ≤ s.n ∧ Above p t s.n t := by
  unfold ask
  split
  · rename_i e
    subst t
    exact iff_of_true rfl ⟨Nat.zero_le _, fun _ _ _ ↦ Nat.zero_le _⟩
  split
  · simp only [Bool.false_eq_true, false_iff]
    exact fun ht ↦ False.elim (by omega)
  have cap : t ≤ s.n := by omega
  let i := s.owner (t - 1)
  obtain ⟨lo, hi, le, _⟩ := h.location (by omega) cap (i := i) rfl
  have count := h.count
  rw [and_iff_right cap]
  change ((s.masks i).testBit (t - 1 - s.starts i) &&
    (if i = s.b then true else fullCheck s i t && tailCheck s t)) = true ↔ _
  rw [Bool.and_eq_true]
  split
  · rename_i e
    rw [e] at lo ⊢
    rw [and_iff_left rfl, mask_spec (h.current (by omega)) lo (by omega), ← count]
  · have lt : i < s.b := by omega
    rw [mask_spec (h.filled _ lt) lo (by rw [← base_step]; exact hi), ← base_step,
      Bool.and_eq_true, fullCheck_spec h.toGood lt, tailCheck_spec h.toGood,
      above_glue_adj (base_mono lt) (by omega)]
    exact above_glue_adj hi ((base_mono lt).trans (by omega))

theorem above_agree (eq : ∀ j, j ≤ n → p j = q j) (cap : u ≤ n) :
    Above p l u t ↔ Above q l u t := by
  constructor
  · intro h j hj je
    rw [← eq _ (je.trans cap)]
    exact h j hj je
  · intro h j hj je
    rw [eq _ (je.trans cap)]
    exact h j hj je

theorem slice_agree {c : Nat} (eq : ∀ j, j ≤ s.n → p j = q j) (cap : base i + c ≤ s.n)
    (slice : Slice p s i c) : Slice q s i c := by
  exact ⟨slice.1, fun t ↦ (slice.2.1 t).trans (above_agree eq cap),
    fun z hz ↦ (slice.2.2 z hz).trans (above_agree eq cap)⟩

theorem Valid.agree (h : Valid p s) (eq : ∀ j, j ≤ s.n → p j = q j) : Valid q s := by
  have count := h.count
  constructor
  · refine ⟨count, h.logs, h.owner, ?_, ?_, ?_⟩
    · intro i hi
      apply slice_agree eq _ (h.filled _ hi)
      rw [← base_step]
      exact (base_mono hi).trans (by omega)
    · exact fun hr ↦ slice_agree eq count.ge (h.current hr)
    · intro i k hi hk ready t
      exact (h.rows i k hi hk ready t).trans (above_agree eq ((base_mono hi).trans (by omega)))
  · exact h.room

theorem Valid.push (h : Valid p s) (x : Nat) :
    Valid (put p (s.n + 1) x) (s.push x) := by
  have old := h.agree (q := put p (s.n + 1) x) fun j hj ↦
    (put_other (by omega) p x).symm
  simpa only [put_here] using push_valid old

theorem push_spec (h : Valid p s) (x t : Nat) :
    (s.push x).ask t = true ↔ t = s.n + 1 ∨ (s.ask t = true ∧ t ≤ x) := by
  rw [ask_spec (h.push x), push_n, ask_spec h]
  by_cases hit : t = s.n + 1
  · subst t
    exact iff_of_true ⟨Nat.le_refl _, fun _ _ _ ↦ False.elim (by omega)⟩ (.inl rfl)
  by_cases cap : t ≤ s.n
  · rw [above_last cap, put_here, above_agree (p := put p (s.n + 1) x) (q := p)
      (n := s.n) (fun _ hj ↦ put_other (by omega) p x) (Nat.le_refl _),
      or_iff_right hit, and_iff_right cap, and_iff_right (show t ≤ s.n + 1 by omega)]
  · exact iff_of_false (fun h ↦ by omega) (fun h ↦ by omega)

inductive Built : Index → Prop
  | init : Built empty
  | push {s : Index} {x : Nat} (old : Built s) (cap : x ≤ s.n) : Built (s.push x)

theorem Built.valid (h : Built s) : ∃ p, Valid p s := by
  induction h with
  | init => exact ⟨_, empty_valid (fun _ ↦ 0)⟩
  | push _ _ ih =>
    obtain ⟨_, valid⟩ := ih
    exact ⟨_, valid.push _⟩

end Proofs.BeeKEM.Variants.C1.Range.Index
