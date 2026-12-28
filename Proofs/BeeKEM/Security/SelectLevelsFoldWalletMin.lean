module

public import Proofs.BeeKEM.Security.SelectLevelsFoldFullResult

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Accounting

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Finset TracePlan

variable {P : Suite} {n m q h : Nat} {hh : 0 < h} {k d j l : Nat}
    {t : Transcript (User m)} {i : Slot q} {s : View} {b : User m}

open Proximity

variable {v : BeeKEM.Sample (User m) P} {a : User m}

open Neighborhood (Coord)
open Online

open LeafChoice (blocked)
open Exposure (fee)

theorem smaller (x y : Nat) :
    (x+y).choose x = (x+y).choose (min x y) := by
  rcases le_total x y with le|le
  · rw [min_eq_left le]
  rw [min_eq_right le,Nat.choose_symm_add]

theorem product_min (a b c d : Nat) :
    (a+b).choose a * (c+d).choose c ≤ ((a+b)+(c+d)).choose (min a b + min c d) := by
  have le := Native.Pricing.product (min a b) (max a b) (min c d) (max c d)
  rw [min_add_max,min_add_max] at le
  rw [smaller a b,smaller c d]
  exact le

theorem edits_lower : 2^Cuts.edits hh k i t ≤ Cuts.price hh k i t := by
  have lower (x y : Nat) : 2^min x y ≤ (x+y).choose x := by
    rw [smaller]
    exact Cuts.Size.lower (by omega)
  rw [Cuts.edits,pow_add]
  exact Nat.mul_le_mul (lower _ _) (lower _ _)

theorem edits_peak {N R : Nat} (cap : Cuts.total hh k i t ≤ N)
    (small : Cuts.edits hh k i t ≤ R) : Cuts.price hh k i t ≤ peak N R :=
  (product_min _ _ _ _).trans ((Nat.choose_le_choose _ cap).trans (choose_peak small))

theorem edits_zero : Cuts.edits hh k i t = 0 ↔ Cuts.price hh k i t = 1 := by
  constructor
  · intro small
    have hi := edits_peak (le_refl (Cuts.total hh k i t)) small.le
    simp [peak] at hi
    exact hi.antisymm (Cuts.first_pos.trans_le Cuts.first_le)
  intro one
  have le := edits_lower (hh := hh) (k := k) (i := i) (t := t)
  rw [one] at le
  by_contra! nonzero
  have low : 2^1 ≤ 2^Cuts.edits hh k i t :=
    Nat.pow_le_pow_right (by decide) (Nat.pos_of_ne_zero nonzero)
  exact (show ¬ (2^1 : Nat) ≤ 1 by decide) (low.trans le)

theorem zero_clear (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t)
    (zero : Cuts.edits hh k i t = 0) : Cuts.Full hh k i t := by
  have sep {α : Type} (a b : Finset α) (no : min a.card b.card = 0) : Disjoint a b := by
    rcases le_total a.card b.card with le|le
    · rw [min_eq_left le] at no
      simp [card_eq_zero.mp no]
    rw [min_eq_right le] at no
    simp [card_eq_zero.mp no]
  rw [Cuts.edits,Nat.add_eq_zero_iff] at zero
  exact (Cuts.full_iff run hit).mpr ⟨sep _ _ zero.1,sep _ _ zero.2⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Accounting
