module

public import Mathlib.Data.List.Sort

@[expose] public section

namespace BeeKEMVariants.Dynamic.Directory

abbrev Bits := Array Bool

def span (k : Bits) := 2 * k.size + 1

def bit (k : Bits) (i : Nat) :=
  if i % 2 = 0 then decide (i / 2 < k.size) else k[i / 2]?.getD false

def Agree (x y : Bits) (n : Nat) : Prop :=
  ∀ i < n, bit x i = bit y i

variable {x y z : Bits} {m n : Nat}

theorem bit_even (x : Bits) (i : Nat) : bit x (2*i) = decide (i < x.size) := by
  rw [bit, ite_eq_left (by omega), show 2*i/2 = i by omega]

theorem bit_odd (x : Bits) (i : Nat) (h : i < x.size) : bit x (2*i+1) = x[i] := by
  rw [bit, ite_eq_right (by omega), show (2*i+1)/2 = i by omega, Array.getElem?_eq_getElem h]
  rfl

theorem Agree.symm (h : Agree x y n) : Agree y x n := fun i hi ↦ (h i hi).symm

theorem Agree.trans (a : Agree x y n) (b : Agree y z n) : Agree x z n :=
  fun i hi ↦ (a i hi).trans (b i hi)

theorem Agree.mono (a : Agree x y n) (le : m ≤ n) : Agree x y m :=
  fun i hi ↦ a i (hi.trans_le le)

theorem Agree.full (a : Agree x y (span x)) : x = y := by
  have size : x.size = y.size := by
    rcases lt_trichotomy x.size y.size with lt | eq | gt
    · have diff := a (2*x.size) (by unfold span; omega)
      simp only [bit_even, lt, not_lt.mpr le_rfl, decide_true, decide_false] at diff
      contradiction
    · exact eq
    · have diff := a (2*y.size) (by unfold span; omega)
      simp only [bit_even, gt, not_lt.mpr le_rfl, decide_true, decide_false] at diff
      contradiction
  apply Array.ext size
  intro i hx hy
  have eq := a (2*i+1) (by unfold span; omega)
  rwa [bit_odd _ _ hx, bit_odd _ _ hy] at eq

structure Diff (x y : Bits) (d : Nat) : Prop where
  before : Agree x y d
  apart : bit x d ≠ bit y d

theorem Diff.left {d : Nat} (h : Diff x y d) : d < span x := by
  by_contra! le
  exact h.apart (congrArg (fun k ↦ bit k d) (h.before.mono le).full)

theorem Diff.right {d : Nat} (h : Diff x y d) : d < span y := by
  exact Diff.left (x := y) (y := x) ⟨h.before.symm, Ne.symm h.apart⟩

def scan (x y : Bits) (start : Nat) : Nat → Nat × Nat
  | 0 => (start, 1)
  | fuel + 1 =>
    if bit x start = bit y start then
      let later := scan x y (start+1) fuel
      (later.1, later.2+1)
    else (start, 1)

theorem scan_spec (x y : Bits) (start fuel : Nat) (eq : Agree x y start) :
    let out := scan x y start fuel
    out.2 ≤ fuel + 1 ∧ (Diff x y out.1 ∨ (out.1 = start + fuel ∧ Agree x y out.1)) := by
  induction fuel generalizing start with
  | zero => exact ⟨le_rfl, .inr ⟨rfl,eq⟩⟩
  | succ fuel ih =>
    by_cases same : bit x start = bit y start
    · have grow : Agree x y (start+1) := by
        intro i hi
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt | rfl
        · exact eq i lt
        exact same
      obtain ⟨cost, result⟩ := ih (start+1) grow
      simp only [scan, same, ite_true]
      refine ⟨Nat.succ_le_succ cost, result.imp_right ?_⟩
      exact fun h ↦ ⟨h.1.trans (by omega), h.2⟩
    simp only [scan, ite_eq_right same]
    exact ⟨Nat.succ_pos _, .inl ⟨eq,same⟩⟩

def compareBits (x y : Bits) := scan x y 0 (span x)

theorem compareBits_spec (x y : Bits) :
    let out := compareBits x y
    out.2 ≤ span x + 1 ∧
    ((out.1 = span x ∧ x = y) ∨ (out.1 < span x ∧ Diff x y out.1)) := by
  obtain ⟨cost, diff | ⟨stop,eq⟩⟩ := scan_spec x y 0 (span x) (fun _ lt ↦ by omega)
  · exact ⟨cost, .inr ⟨diff.left, diff⟩⟩
  rw [Nat.zero_add] at stop
  rw [stop] at eq
  exact ⟨cost, .inl ⟨stop, eq.full⟩⟩

end BeeKEMVariants.Dynamic.Directory
