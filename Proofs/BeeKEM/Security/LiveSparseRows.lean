module

public import Proofs.BeeKEM.Security.SelectFinite
public import Proofs.BeeKEM.Security.LiveAllowedSchedule

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select

open MeasureTheory IdealSecret Batch.Path AllowedTargets

variable {m q L B R E : Nat} {F : Plan m q L}

structure Sparse (F : Plan m q L) (B R E : Nat) where
  targets : AllowedTargets.Table q B E
  rows : Fin B → Fin L → Fin R → Slot q
  ordered : ∀ i r, StrictMono (rows i r)
  covers : ∀ i r j, (F.mask (targets.index i) r).row j = true → ∃ l, rows i r l = j

namespace Sparse

variable (J : Sparse F B R E)

def trim {α : Type} (D : Slot q → Fin L → Slot q → α) :
    Fin B → Fin L → Fin R → α :=
  fun i r l ↦ D (J.targets.index i) r (J.rows i r l)

def cells {α : Type} (D : Slot q → Fin L → Slot q → α) : Fin (B*L*R) → α :=
  combine (combine (J.trim D))

def point (i : Fin B) (r : Fin L) (n : Nat) : Nat :=
  if h : n < R then (J.rows i r ⟨n,h⟩).val else q+1

variable (i : Fin B) (r : Fin L)

theorem at_row (l : Fin R) : J.point i r l.val = (J.rows i r l).val := by
  simp [point]

theorem last_point : J.point i r R = q+1 := by simp [point]

theorem through (n : Nat) : J.point i r n ≤ q+1 := by
  unfold point
  split
  · exact Nat.le_of_lt (Fin.isLt _)
  · exact le_rfl

theorem first_row (l : Fin R) : J.point i r 0 ≤ (J.rows i r l).val := by
  have pos := (Nat.zero_le l.val).trans_lt l.isLt
  rw [point, dite_eq_left pos]
  exact (J.ordered i r).monotone (show (⟨0,pos⟩ : Fin R) ≤ l from Nat.zero_le _)

theorem after_row (l : Fin R) : (J.rows i r l).val+1 ≤ J.point i r (l.val+1) := by
  unfold point
  split
  · next h => exact J.ordered i r (show l < (⟨l.val+1,h⟩ : Fin R) from Nat.lt_succ_self _)
  · exact (J.rows i r l).isLt

theorem no_earlier (j : Slot q) (lt : j.val < J.point i r 0) :
    (F.mask (J.targets.index i) r).row j = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨l, rfl⟩ := J.covers i r j yes
  exact Nat.not_lt.mpr (J.first_row i r l) lt

theorem no_between (l : Fin R) (j : Slot q) (lo : (J.rows i r l).val+1 ≤ j.val)
    (hi : j.val < J.point i r (l.val+1)) :
    (F.mask (J.targets.index i) r).row j = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨u, rfl⟩ := J.covers i r j yes
  have later : l < u := (J.ordered i r).lt_iff_lt.mp lo
  have lt : l.val+1 < R := Nat.lt_of_le_of_lt later u.isLt
  rw [point, dite_eq_left lt] at hi
  exact Nat.not_lt.mpr ((J.ordered i r).monotone (show (⟨l.val+1,lt⟩ : Fin R) ≤ u from later)) hi

section Rates

variable {P : Suite} {n h : Nat} [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
    (hh : 0 < h) (g : MapKey P n) (fill : P.SK) (k : Nat) (A : Derived.Tagged P n m q)
    (pad : Bits n) (S : Sources P Unit)

local notation "rate" => prob F hh g fill k A pad (J.targets.index i) r S

theorem skip {lo hi : Nat} (le : lo ≤ hi) (lim : hi ≤ q+1)
    (off : ∀ j : Slot q, lo ≤ j.val → j.val < hi →
      (F.mask (J.targets.index i) r).row j = false) :
    rate lo = rate hi := by
  induction hi, le using Nat.le_induction with
  | base => rfl
  | succ j le ih =>
    refine (ih (Nat.le_of_succ_le lim) fun l left right ↦ off l left
      (Nat.lt_succ_of_lt right)).trans ?_
    have stop := off ⟨j,lim⟩ le (Nat.lt_succ_self j)
    funext b
    unfold prob
    apply congrArg
    ext w
    exact iff_of_eq (congrArg (· = true) (idle_run F hh g fill k A pad _ r
      ⟨j,lim⟩ stop b w (j+1) ⟨Nat.le_succ _, le_rfl⟩))

theorem initial_rate : rate 0 = rate (J.point i r 0) :=
  J.skip i r hh g fill k A pad S (Nat.zero_le _) (J.through i r 0) fun j _ ↦ J.no_earlier i r j

theorem next_rate (l : Fin R) : rate ((J.rows i r l).val+1) = rate (J.point i r (l.val+1)) :=
  J.skip i r hh g fill k A pad S (J.after_row i r l) (J.through i r _) (J.no_between i r l)

noncomputable def compact (l : Nat) : Bool → ℝ :=
  rate (J.point i r l)

theorem jump (l : Fin R) (b : Bool) {x y : ℝ}
    (step : rate (J.rows i r l).val b = x ∧ rate ((J.rows i r l).val+1) b = y) :
    J.compact i r hh g fill k A pad S l.val b = x ∧
      J.compact i r hh g fill k A pad S (l.val+1) b = y := by
  simp only [compact, at_row, ← next_rate, step.1, step.2, and_self]

theorem finish (last : diff (rate (q+1)) = 0) :
    diff (J.compact i r hh g fill k A pad S R) = 0 := by
  rw [compact, last_point, last]

end Rates

section Sum

variable {P : Suite} {n h : Nat} [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
    [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]
    {hh : 0 < h} {K : Keys P} {e : P.SK ↪ Bits n} {k : Nat}
    {f : Transform (Draw P m q h) n} {g : MapKey P n} {S : Sources P Unit}
    {A : Derived.Tagged P n m q} (fill : P.SK) (pad : Bits n)

theorem reduce (go : Matches g e f) (v : Two.Consistent S K)
    (limit : ∀ t, Game.QueryBound (A t) (q+1)) (room : Nat.clog 2 (q+2) < h)
    (scope : Scope F hh K e f S A k)
    (ok : J.targets.Scores (generate m q h hh K e) f (fun x ↦ A (Derived.tags x)) k) :
    ∑ i, ∑ r, diff (prob F hh g fill k A pad i r S 0) =
      ∑ j, diff (combine (fun i r ↦ J.compact i r hh g fill k A pad S) j 0) := by
  let D := generate m q h hh K e
  let player := fun x : Draw P m q h ↦ A (Derived.tags x)
  let μ := draws S m q h
  let p := fun i b ↦ ∑ r, prob F hh g fill k A pad i r S 0 b
  have first (i : Slot q) (b : Bool) : Screen.slice D f player k μ i.val b = p i b := by
    rw [slice_sum D f player k μ F.part i b]
    exact Finset.sum_congr rfl fun r _ ↦ slice_eq fill pad i r go v limit room scope b
  have total (i : Slot q) : (∑ r, diff (prob F hh g fill k A pad i r S 0)) = diff (p i) := by
    simp only [diff, p, Finset.sum_sub_distrib]
  simp only [total]
  rw [J.targets.reduce D f player k μ p first ok, ← grouped_sum]
  refine Finset.sum_congr rfl fun i _ ↦ (total _).symm.trans ?_
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  exact congrArg diff (J.initial_rate i r hh g fill k A pad S)

end Sum

end Sparse

end Proofs.BeeKEM.Security.Live.Wide.Select
