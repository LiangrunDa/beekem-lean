module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.ProbeLimit

variable {B q L M r : ℕ}

theorem few (large : 10 * (q + 1) ≤ B) (smallL : L ≤ B ^ 6)
    (smallM : M ≤ 2 ^ (B ^ 2)) (tag : 2 ^ r ≤ 4 * L ^ q * M ^ q) :
    r < B ^ 3 := by
  have ten : 10 ≤ B := by omega
  have pos : 0 < B := by omega
  have six : B * 6 ≤ B ^ 2 := by nlinarith
  have one : 1 ≤ B ^ 2 := by nlinarith
  have bound : 2 + B * 6 * q + B ^ 2 * q < B ^ 3 := by
    calc
      _ ≤ 2 + B ^ 2 * q + B ^ 2 * q :=
        Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ six) _) _
      _ ≤ B ^ 2 * (2 * q + 2) := by nlinarith
      _ < B ^ 2 * B := Nat.mul_lt_mul_of_pos_left (by omega) one
      _ = _ := by ring
  have colors : L ≤ 2 ^ (B * 6) := by
    rw [pow_mul]
    exact smallL.trans (Nat.pow_le_pow_left (Nat.lt_two_pow_self.le) _)
  have count : 2 ^ r < 2 ^ (B ^ 3) := by
    calc
      _ ≤ 4 * L ^ q * M ^ q := tag
      _ ≤ 4 * (2 ^ (B * 6)) ^ q * (2 ^ (B ^ 2)) ^ q :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left colors _))
          (Nat.pow_le_pow_left smallM _)
      _ = 2 ^ (2 + B * 6 * q + B ^ 2 * q) := by
        rw [pow_add, pow_add, pow_mul 2 (B * 6), pow_mul 2 (B ^ 2), show (2 : ℕ) ^ 2 = 4 from rfl]
      _ < _ := Nat.pow_lt_pow_right (by decide) bound
  by_contra! rev
  exact count.not_ge (Nat.pow_le_pow_right (by decide) rev)

theorem many (large : 10 * (q + 1) ≤ B) (smallL : L ≤ B ^ 6)
    (rows : (B ^ 4) ^ (6 * q + 3) ≤ 4 * L ^ q * r ^ (6 * q + 3)) :
    B ^ 3 < r := by
  by_contra! cap
  let k := 6 * q + 3
  have ten : 10 ≤ B := by omega
  have pos : 0 < B := by omega
  have four : 4 < B ^ 3 :=
    lt_of_lt_of_le (by decide : 4 < (10 : ℕ) ^ 3) (Nat.pow_le_pow_left ten _)
  have beyond : 4 * L ^ q * r ^ k < (B ^ 4) ^ k := by
    calc
      _ ≤ 4 * (B ^ 6) ^ q * (B ^ 3) ^ k :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left smallL _))
          (Nat.pow_le_pow_left cap _)
      _ = 4 * B ^ (6 * q + 3 * k) := by rw [mul_assoc, pow_add B (6 * q) (3 * k), pow_mul B 6, pow_mul B 3]
      _ < B ^ 3 * B ^ (6 * q + 3 * k) :=
        Nat.mul_lt_mul_of_pos_right four (Nat.pow_pos pos)
      _ = (B ^ 4) ^ k := by
        rw [← pow_add, ← pow_mul, show 3 + (6 * q + 3 * k) = 4 * k from by unfold k; omega]
  exact beyond.not_ge rows

theorem impossible_at (large : 10 * (q + 1) ≤ B) (smallL : L ≤ B ^ 6)
    (smallM : M ≤ 2 ^ (B ^ 2))
    (rows : (B ^ 4) ^ (6 * q + 3) ≤ 4 * L ^ q * r ^ (6 * q + 3))
    (tag : 2 ^ r ≤ 4 * L ^ q * M ^ q) : False :=
  (many large smallL rows).asymm (few large smallL smallM tag)

theorem impossible (large : 10 * (q + 1) ≤ B) (smallL : L ≤ B ^ 6)
    (smallM : M ≤ 2 ^ (B ^ 2))
    (pair : ∃ r ≤ B ^ 4, (B ^ 4) ^ (6 * q + 3) ≤ 4 * L ^ q * r ^ (6 * q + 3) ∧
      2 ^ r ≤ 4 * L ^ q * M ^ q) : False := by
  obtain ⟨_, _, rows, tag⟩ := pair
  exact impossible_at large smallL smallM rows tag

theorem colors {S u : ℕ} (writes : S ≤ u * B ^ 4) (room : 2 * u + 1 ≤ B ^ 2) :
    2 * S + 1 ≤ B ^ 6 := by
  have pos : 0 < B := by
    by_contra! no
    obtain rfl : B = 0 := by omega
    simp at room
  calc
    _ ≤ 2 * (u * B ^ 4) + B ^ 4 := Nat.add_le_add (Nat.mul_le_mul_left _ writes) (Nat.pow_pos pos)
    _ = (2 * u + 1) * B ^ 4 := by ring
    _ ≤ B ^ 2 * B ^ 4 := Nat.mul_le_mul_right _ room
    _ = _ := by ring

theorem labels {a v w : ℕ} (size : a * v ≤ 2 ^ w) (room : w + 1 ≤ B ^ 2) :
    a * v + 1 ≤ 2 ^ (B ^ 2) := by
  calc
    _ ≤ 2 ^ w + 2 ^ w := Nat.add_le_add size (Nat.pow_pos (by decide))
    _ = 2 ^ (w + 1) := by rw [pow_succ, Nat.mul_two]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) room

theorem from_writes {S u a v w : ℕ} (large : 10 * (q + 1) ≤ B)
    (writes : S ≤ u * B ^ 4) (cap : 2 * u + 1 ≤ B ^ 2)
    (size : a * v ≤ 2 ^ w) (bits : w + 1 ≤ B ^ 2)
    (pair : ∃ r ≤ B ^ 4, (B ^ 4) ^ (6 * q + 3) ≤ 4 * (2 * S + 1) ^ q * r ^ (6 * q + 3) ∧
      2 ^ r ≤ 4 * (2 * S + 1) ^ q * (a * v + 1) ^ q) : False :=
  impossible large (colors writes cap) (labels size bits) pair

def rows (B q : ℕ) := (2 * B ^ 4) ^ (6 * q + 3)

theorem rows_le (large : 2 ≤ B) (q : ℕ) : rows B q ≤ B ^ (5 * (6 * q + 3)) := by
  rw [rows, pow_mul B 5]
  apply Nat.pow_le_pow_left
  calc
    _ ≤ B * B ^ 4 := Nat.mul_le_mul_right _ large
    _ = _ := by ring

def scale (q u w c : ℕ) := 10 * (q + 1) + 2 * u + w + 5 * c * (6 * q + 3) + 2

theorem poly_labels {a v u w c : ℕ} (scaleB : B = scale q u w c)
    (size : a * v ≤ 2 ^ w * rows B q ^ c) : a * v + 1 ≤ 2 ^ (B ^ 2) := by
  have big : w + 5 * c * (6 * q + 3) + 2 ≤ B := by unfold scale at scaleB; omega
  have pos : 2 ≤ B := by omega
  have logB : rows B q ≤ 2 ^ (B * (5 * (6 * q + 3))) := by
    rw [pow_mul 2 B]
    exact (rows_le pos q).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
  apply labels (w := w + B * (5 * (6 * q + 3)) * c)
  · rw [pow_add, pow_mul 2 (B * (5 * (6 * q + 3)))]
    exact size.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left logB _))
  · have fit := Nat.mul_le_mul_left B big
    have more := Nat.mul_le_mul_right (w + 1) (by omega : 1 ≤ B)
    nlinarith

theorem polynomial {S u a v w c : ℕ} (scaleB : B = scale q u w c)
    (writes : S ≤ u * B ^ 4) (size : a * v ≤ 2 ^ w * rows B q ^ c)
    (pair : ∃ r ≤ B ^ 4, (B ^ 4) ^ (6 * q + 3) ≤ 4 * (2 * S + 1) ^ q * r ^ (6 * q + 3) ∧
      2 ^ r ≤ 4 * (2 * S + 1) ^ q * (a * v + 1) ^ q) : False := by
  have big : 10 * (q + 1) ≤ B := by unfold scale at scaleB; omega
  have cap : 2 * u + 1 ≤ B := by unfold scale at scaleB; omega
  exact impossible big (colors writes (by nlinarith)) (poly_labels scaleB size) pair

end Proofs.BeeKEM.Variants.C1.ProbeLimit
