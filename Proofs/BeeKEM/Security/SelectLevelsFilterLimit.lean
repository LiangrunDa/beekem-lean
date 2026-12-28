module

public import Proofs.BeeKEM.Security.SelectLevelsFilterResidual

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.FilterBook

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} {d j k u v : Nat}

open Finset
open Reserve (Covers Protects Policy skip tip)

variable {i j : Slot q} {t : Transcript (User m)} {M : Mask q}

theorem length_le (log : Timing.Actual t.dag t.log) (hit : Screen.Accept k i.val t) :
    (bar i t).card + (need k i t).card ≤ i.val+1 := by
  rw [← card_union_of_disjoint (separate log hit),← Fin.card_Iic i]
  apply card_le_card
  intro j mem
  exact mem_Iic.mpr ((mem_union.mp mem).elim earlier (fun need ↦ (mem_need.mp need).1))

theorem by_slot (log : Timing.Actual t.dag t.log) (hit : Screen.Accept k i.val t) :
    price k i t ≤ 2^(i.val+1) :=
  price_two.trans (Nat.pow_le_pow_right (by decide) (length_le log hit))

def limit (q : Nat → Nat) (r b : Nat) := fun z ↦ (q z + 1)^r + (z^b+1)

theorem limit_pos (q : Nat → Nat) (r b z : Nat) : 0 < limit q r b z := by
  unfold limit
  omega

theorem limit_poly {q : Nat → Nat} (pq : PolyBound q) (r b : Nat) :
    PolyBound (limit q r b) :=
  (Phase.Learning.BatchFit.Many.Meter.pow_poly (pq.add (PolyBound.const 1)) r).add
    ((show PolyBound (fun z ↦ z^b) from ⟨b,0,fun _ _ ↦ le_rfl⟩).add (PolyBound.const 1))

def Small (z r b k : Nat) (i : Slot q) (t : Transcript (User m)) :=
  let u := (Participation.authors i t).card
  let v := (need k i t).card
  min u v ≤ r ∨ u+v ≤ Nat.log 2 (z^b+1)

variable {Q : Nat → Nat} {z r b : Nat} {j : Slot (Q z)}

theorem price_limit (log : Timing.Actual t.dag t.log) (hit : Screen.Accept k j.val t)
    (ok : Small z r b k j t) : price k j t ≤ limit Q r b z := by
  rcases ok with lo|lo
  · exact (price_pow log hit lo).trans (Nat.le_add_right _ _)
  rw [← bar_card log hit.2.2] at lo
  exact price_two.trans ((Nat.pow_le_pow_right (by decide) lo).trans
    ((Nat.pow_log_le_self _ (Nat.succ_ne_zero _)).trans (Nat.le_add_left _ _)))

theorem small_of_early (log : Timing.Actual t.dag t.log) (hit : Screen.Accept k i.val t)
    (lo : i.val+1 ≤ Nat.log 2 (z^b+1)) : Small z r b k i t :=
  Or.inr (by rw [← bar_card log hit.2.2]; exact (length_le log hit).trans lo)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.FilterBook
