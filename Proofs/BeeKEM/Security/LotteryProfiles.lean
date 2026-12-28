module

public import Proofs.BeeKEM.Security.LotterySharing

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Sharing

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h k L d M : Nat}

open Neighborhood (Coord value)
open CoveringArray (Agrees)

abbrev Profiles (m q L : Nat) := Slot q → Fin L → Layout m q

variable (F : Profiles m q L) (d k : Nat) (i : Slot q) (t : Transcript (User m))

def Accepts (a : Fin L) : Prop :=
  ((F i a).need (Pins.positions k i t)).card ≤ d ∧
    ∃ r, Agrees (Pins.positions k i t) (value (reference m q i t)) ((F i a).read r)

def eligible (a : Fin L) : Bool :=
  decide (((F i a).need (Pins.positions k i t)).card ≤ d) &&
    (F i a).fits (Pins.positions k i t) (value (reference m q i t))

theorem eligible_iff (a : Fin L) : eligible F d k i t a = true ↔ Accepts F d k i t a := by
  rw [eligible, Bool.and_eq_true, decide_eq_true_eq, Layout.fits_iff, Accepts]

def pick : Option (Fin L) := (List.finRange L).find? (eligible F d k i t)

theorem found : (pick F d k i t).isSome = true ↔ ∃ a, Accepts F d k i t a := by
  unfold pick
  cases eq : (List.finRange L).find? (eligible F d k i t) with
  | none =>
    refine ⟨fun h ↦ (Bool.false_ne_true h).elim, fun ⟨a,h⟩ ↦ ?_⟩
    exact (List.find?_eq_none.mp eq a (List.mem_finRange a) ((eligible_iff ..).mpr h)).elim
  | some a => exact iff_of_true rfl ⟨a,(eligible_iff ..).mp (List.find?_some eq)⟩

def test : Bool :=
  clear q k t && (List.finRange (q+1)).all fun j ↦
    !Screen.judge k j.val t || (pick F d k j t).isSome

theorem test_iff : test F d k t = true ↔
    clear q k t = true ∧ ∀ j : Slot q, Screen.Accept k j.val t → ∃ a, Accepts F d k j t a := by
  simp only [test, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, forall_true_left,
    Bool.or_eq_true, Bool.not_eq_true', found, ← Screen.judge_iff]
  apply and_congr_right'
  apply forall_congr'
  intro j
  cases Screen.judge k j.val t <;> simp

abbrev Number (m q L d : Nat) := Fin (L * size m q d)

def matchesAt (a : Fin L) (b : Fin (size m q d)) : Bool :=
  let s := Pins.positions k i t
  CoveringArray.hit ((F i a).need s) ((F i a).request s (value (reference m q i t)))
    (seedEquiv m q d b)

def select (r : Number m q L d) : Bool :=
  let z := finProdFinEquiv.symm r
  decide (pick F d k i t = some z.1) && matchesAt F d k i t z.1 z.2

theorem selected_count {a : Fin L} (which : pick F d k i t = some a) :
    (Finset.univ.filter fun r ↦ select F d k i t r).card = copies m q := by
  have good := (eligible_iff ..).mp (List.find?_some (show
    (List.finRange L).find? (eligible F d k i t) = some a from which))
  have sum := Equiv.sum_comp (finProdFinEquiv (m := L) (n := size m q d))
    (fun r ↦ if select F d k i t r then (1 : Nat) else 0)
  rw [Fintype.sum_prod_type] at sum
  conv_lhs at sum =>
    simp only [select, Equiv.symm_apply_apply, which, Option.some.injEq, decide_eq_true_eq,
      Bool.and_eq_true, ite_and]
  simp only [← Finset.ite_sum_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at sum
  simp only [Finset.sum_boole, Nat.cast_id] at sum
  rw [← sum]
  exact count _ _ good.1

theorem count_all (score : Screen.Accept k i.val t) (ok : test F d k t = true) :
    (Finset.univ.filter fun r ↦ select F d k i t r).card = copies m q := by
  have foundOne := (found F d k i t).mpr (((test_iff ..).mp ok).2 i score)
  obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp foundOne
  exact selected_count F d k i t ha

def design : Design m q k (L * size m q d) (copies m q) where
  ok := test F d k
  choose := select F d k
  mask j r :=
    let z : Fin L × Fin (size m q d) := finProdFinEquiv.symm r
    Cover.mask j ((F j z.1).read (fun c ↦ seedEquiv m q d z.2 (.inl c)))
  active _ _ := by simp [Cover.mask]
  count := count_all F d k

end Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Sharing
