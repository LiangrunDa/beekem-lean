module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRangeShort

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

namespace Storage

open Agreement
open Phase.Private.Single
open Reserve (Covers Protects skip tip)
open EndFilter (Test)

variable {Ω : Type} {k Q : Nat} {i : Slot q} {p : Instant.Rule (User m)} {F : Test (User m)}
    {t : Transcript (User m)} {x : User m}

variable {j : Slot q} {N R : Nat} {b : User m}

namespace Personal

variable {s : Finset (User m)} {d : Nat}

theorem mixed_le : (mixed s k i t).card ≤ (active k i t \ s).card :=
  card_le_card (sdiff_subset_sdiff (inter_subset_left.trans subset_union_left) (Subset.refl _))

def per (d : Nat) := 2 + (Nat.clog 2 (d+2) + Nat.clog 2 (d+1))

theorem bits_le (few : ∀ x ∈ mixed s k i t, (reads k i t x).card ≤ d) :
    bits s k i t ≤ (active k i t \ s).card * per d := by
  let n := (active k i t \ s).card
  let c := Nat.clog 2 (d+2) + Nat.clog 2 (d+1)
  have le : (∑ x ∈ mixed s k i t, (Nat.clog 2 ((reads k i t x).card+2) +
      Nat.clog 2 ((reads k i t x).card+1))) ≤ n * c := by
    calc
      _ ≤ ∑ _x ∈ mixed s k i t, c := sum_le_sum fun x hx ↦
        Nat.add_le_add (Nat.clog_mono_right 2 (Nat.add_le_add_right (few x hx) _))
          (Nat.clog_mono_right 2 (Nat.add_le_add_right (few x hx) _))
      _ ≤ n * c := by rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ mixed_le
  rw [bits,per,Nat.mul_add,Nat.mul_two]
  exact Nat.add_le_add_left le _

theorem bits_unmixed (empty : mixed s k i t = ∅) :
    bits s k i t = (active k i t \ s).card * 2 := by
  simp only [bits,empty,sum_empty,add_zero,Nat.mul_two]

end Personal

end Storage

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
