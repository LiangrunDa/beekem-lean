module

public import Proofs.BeeKEMVariants.D1.Tables.SpacePull

@[expose] public section

namespace BeeKEMVariants.Dynamic.Space.Buffers

open HotRoster CatchUp

variable {M n h : ℕ}

def peak : ℕ → List (Key M) → ℕ
  | 0, xs => xs.length+1
  | _+1, [] => 1
  | _+1, [_] => 2
  | d+1, x::y::xs =>
    let input := x::y::xs
    let u := halve input
    let left := order d u.left
    let right := order d u.right
    let result := CatchUp.merge left.1 right.1
    1 + input.length + u.left.length + u.right.length +
      max u.frames (max (peak d u.left)
        (left.1.length + max (peak d u.right)
          (right.1.length + result.1.length + result.2)))

theorem order_space (d : ℕ) (xs : List (Key M)) :
    (order d xs).1.length = xs.length ∧ peak d xs ≤ 9*xs.length + 1 := by
  induction d generalizing xs with
  | zero =>
    exact ⟨rfl,by change xs.length+1 ≤ 9*xs.length+1; omega⟩
  | succ d ih =>
    match xs with
    | [] => exact ⟨rfl,le_rfl⟩
    | [_] => exact ⟨rfl,by change 2 ≤ 10; decide⟩
    | x::y::ys =>
      let xs := x::y::ys
      let u := halve xs
      obtain ⟨perm,sm,balanced,frame⟩ := halve_spec xs
      have size := perm.length_eq
      rw [List.length_append] at size
      have lower : 2 ≤ xs.length := by simp [xs]
      obtain ⟨l,il⟩ := ih u.left
      obtain ⟨r,ir⟩ := ih u.right
      have out := (merge_perm (order d u.left).1 (order d u.right).1).length_eq
      rw [List.length_append,l,r] at out
      have call := (merge_spec (order d u.left).1 (order d u.right).1).2
      rw [l,r] at call
      rw [order,peak]
      exact ⟨out.trans size,by
        change 1 + xs.length + u.left.length + u.right.length +
          max u.frames (max (peak d u.left)
            ((order d u.left).1.length + max (peak d u.right)
              ((order d u.right).1.length +
                (CatchUp.merge (order d u.left).1 (order d u.right).1).1.length +
                (CatchUp.merge (order d u.left).1 (order d u.right).1).2))) ≤ 9*xs.length + 1
        change u.right.length ≤ u.left.length at sm
        change u.left.length ≤ u.right.length + 1 at balanced
        change u.frames = xs.length+1 at frame
        change u.left.length + u.right.length = xs.length at size
        omega⟩

def freshRoom (z : Buffer M) (old : Fin M → Option ℕ) :=
  let chosen := select (z.newKey old) z.pending
  let q := count chosen.1
  let sorted := CatchUp.sort chosen.1
  let distinct := CatchUp.unique sorted.1
  z.pending.length + chosen.2 + chosen.1.length + q.2 +
    peak q.1 chosen.1 + sorted.1.length + distinct.2 + distinct.1.length

theorem candidates (z : Buffer M) (old : Fin M → Option ℕ) (bound : z.pending.length ≤ h) :
    freshRoom z old ≤ 16*h+4 := by
  let xs := z.pending.filter (z.newKey old)
  have length : xs.length ≤ h := (List.length_filter_le ..).trans bound
  obtain ⟨p,ord,_⟩ := sort_spec xs length
  have count := (unique_spec _ ord).2.2
  have small (ys : List (Key M)) : (CatchUp.unique ys).1.length ≤ ys.length := by
    induction ys with
    | nil => exact Nat.zero_le _
    | cons a as ih =>
      rw [CatchUp.unique,List.length_cons]
      split <;> simp only [List.length_cons] <;> omega
  have limit := small (CatchUp.sort xs).1
  have sort := (order_space xs.length xs).2
  have exact := p.length_eq
  unfold freshRoom
  rw [select_spec]
  change z.pending.length + (z.pending.length+1) + xs.length + (CatchUp.count xs).2 +
    peak (CatchUp.count xs).1 xs + (CatchUp.sort xs).1.length +
      (CatchUp.unique (CatchUp.sort xs).1).2 +
      (CatchUp.unique (CatchUp.sort xs).1).1.length ≤ _
  rw [count_spec]
  dsimp only
  omega

end BeeKEMVariants.Dynamic.Space.Buffers
