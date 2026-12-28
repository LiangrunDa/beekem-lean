module

public import Proofs.BeeKEMVariants.D1.Index.RangeRows

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.Range

structure Index where
  n : Nat
  b : Nat
  r : Nat
  logs : Bank
  owner : Bank
  starts : Bank
  masks : Bank
  mins : Bank
  tab : Bank

namespace Index

def empty : Index :=
  ⟨0, 0, 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0⟩

def nextLog (logs : Bank) (n : Nat) : Nat :=
  if n = 0 then 0 else logs ((n + 1) / 2 - 1) + 1

def mark (m r cut : Nat) : Nat := (m &&& (2^cut - 1)) ||| 2^r

def feed (s : Index) (x : Nat) : Index :=
  ⟨s.n + 1, s.b, s.r + 1,
    put s.logs s.n (nextLog s.logs s.n),
    put s.owner s.n s.b,
    put s.starts s.b (s.n - s.r),
    put s.masks s.b (mark (s.masks s.b) s.r (x - (s.n - s.r))),
    put s.mins s.b (if s.r = 0 then x else min (s.mins s.b) x),
    advance s.starts s.logs s.tab s.b s.r⟩

def finish (s : Index) : Index :=
  { s with b := s.b + 1, r := 0, tab := put s.tab (s.starts s.b) (s.mins s.b) }

def push (s : Index) (x : Nat) : Index :=
  let a := feed s x
  if a.r = a.logs a.b + 1 then finish a else a

def Slice (p : Bank) (s : Index) (i c : Nat) : Prop :=
  s.starts i = base i ∧
  (∀ t, t ≤ s.mins i ↔ Above p (base i) (base i + c) t) ∧
  (∀ z, z < c → ((s.masks i).testBit z = true ↔
    Above p (base i + z + 1) (base i + c) (base i + z + 1)))

structure Good (p : Bank) (s : Index) : Prop where
  count : s.n = base s.b + s.r
  logs : Logs s.logs s.n
  owner : ∀ j, j < s.n → base (s.owner j) ≤ j ∧ j < base (s.owner j + 1)
  filled : ∀ i, i < s.b → Slice p s i (width i)
  current : 0 < s.r → Slice p s s.b s.r
  rows : Rows p s.tab s.b s.r

structure Valid (p : Bank) (s : Index) : Prop extends Good p s where
  room : s.r < width s.b

variable {s : Index} {p logs : Bank} {i j m n r c z x : Nat}

theorem Good.cap (h : Good p s) : s.b ≤ s.n := by
  have := h.count
  have := base_ge s.b
  omega

theorem Good.starts (h : Good p s) : Starts s.starts s.b :=
  fun i hi ↦ (h.filled i hi).1

theorem empty_valid (p : Bank) : Valid p empty := by
  constructor
  · refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
    · exact fun _ h ↦ False.elim (Nat.not_lt_zero _ h)
    · exact fun _ h ↦ False.elim (Nat.not_lt_zero _ h)
    · exact fun _ h ↦ False.elim (Nat.not_lt_zero _ h)
    · exact fun h ↦ False.elim (Nat.lt_irrefl _ h)
    · exact fun _ _ h ↦ False.elim (Nat.not_lt_zero _ h)
  · exact width_pos _

theorem nextLog_eq (h : Logs logs n) : nextLog logs n = (n + 1).log2 := by
  rw [nextLog, Nat.log2_def]
  by_cases hn : n = 0
  · subst n
    rfl
  · rw [ite_eq_right hn, ite_eq_left (by omega), h _ (by omega),
      show (n + 1) / 2 - 1 + 1 = (n + 1) / 2 by omega]

theorem push_log (h : Logs logs n) : Logs (put logs n (nextLog logs n)) (n + 1) := by
  intro j hj
  by_cases eq : j = n
  · subst j
    rw [put_here, nextLog_eq h]
  · rw [put_other eq, h _ (by omega)]

theorem mark_bit (m r c z : Nat) :
    (mark m r c).testBit z = true ↔ (m.testBit z = true ∧ z < c) ∨ r = z := by
  simp only [mark, Nat.testBit_or, Nat.testBit_and, Nat.testBit_two_pow_sub_one,
    Nat.testBit_two_pow, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]

theorem mark_small (h : c ≤ r) : mark m r c < 2^(r + 1) := by
  have le : 2^c ≤ 2^r := Nat.pow_le_pow_right (by decide) h
  have pos : 0 < 2^r := Nat.pow_pos (by decide)
  rw [mark]
  apply Nat.or_lt_two_pow
  · apply Nat.and_lt_two_pow
    rw [Nat.pow_succ]
    omega
  · rw [Nat.pow_succ]
    omega

theorem feed_current (h : Good p s) :
    Slice p (feed s (p (s.n + 1))) s.b (s.r + 1) := by
  have count := h.count
  have start : s.n - s.r = base s.b := by omega
  simp only [Slice, feed, put_here, start, true_and, ← Nat.add_assoc, ← count]
  constructor
  · intro t
    rw [above_last (by omega)]
    split
    · rename_i zero
      exact (and_iff_right (show Above p (base s.b) s.n t from
        fun j hj hu ↦ False.elim (by omega))).symm
    · rename_i nz
      rw [Nat.le_min, (h.current (by omega)).2.1, ← count]
  · intro z hz
    rw [mark_bit]
    by_cases eq : s.r = z
    · subst z
      exact iff_of_true (.inr rfl) fun j hj je ↦ False.elim (by omega)
    · have lt : z < s.r := by omega
      rw [above_last (by omega), (h.current (by omega)).2.2 z lt, ← count, or_iff_left eq]
      exact and_congr_right' (by omega)

theorem feed_good (h : Valid p s) : Good p (feed s (p (s.n + 1))) := by
  have count := h.count
  have room := h.room
  refine ⟨?_, push_log h.logs, ?_, ?_, fun _ ↦ feed_current h.toGood,
    advance_rows h.rows h.starts h.logs h.cap⟩
  · change s.n + 1 = base s.b + (s.r + 1)
    omega
  · intro j hj
    simp only [feed] at hj ⊢
    by_cases eq : j = s.n
    · subst j
      rw [put_here, base_step]
      omega
    · rw [put_other eq]
      exact h.owner _ (by omega)
  · intro i hi
    change i < s.b at hi
    simp only [Slice, feed, put_other hi.ne]
    exact h.filled i hi

theorem finish_valid (h : Good p s) (eq : s.r = width s.b) : Valid p (finish s) := by
  have cur := h.current (eq.symm ▸ width_pos s.b)
  constructor
  · refine ⟨?_, h.logs, h.owner, ?_, fun e ↦ False.elim (Nat.lt_irrefl _ e), ?_⟩
    · change s.n = base (s.b + 1) + 0
      rw [h.count, base_step, eq, Nat.add_zero]
    · intro i hi
      change i < s.b + 1 at hi
      by_cases e : i = s.b
      · subst i
        rw [eq] at cur
        exact cur
      · exact h.filled _ (by omega)
    · change Rows p (put s.tab (s.starts s.b) (s.mins s.b)) (s.b + 1) 0
      rw [cur.1]
      apply close_rows
      · rw [← eq]
        exact h.rows
      · rw [base_step, ← eq]
        exact cur.2.1
  · exact width_pos _

theorem push_valid (h : Valid p s) : Valid p (push s (p (s.n + 1))) := by
  let a := feed s (p (s.n + 1))
  have good : Good p a := feed_good h
  have lt : a.b < a.n := Nat.lt_succ_of_le h.cap
  have cap : a.r ≤ width a.b := h.room
  change Valid p (if a.r = a.logs a.b + 1 then finish a else a)
  rw [good.logs _ lt, ← width]
  split
  · exact finish_valid good (by assumption)
  · exact ⟨good, by omega⟩

@[simp] theorem push_n (s : Index) (x : Nat) : (push s x).n = s.n + 1 := by
  unfold push
  dsimp only
  split <;> rfl

end Index
end Proofs.BeeKEM.Variants.C1.Range
