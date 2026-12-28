module

public import Proofs.BeeKEM.Security.SelectLevelsFoldStampReach

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

open Neighborhood (Coord)
open TracePlan

namespace Backtrack

variable {i j l : Slot q} {t : Transcript (User m)} {v : BeeKEM.Sample (User m) P}
    {hh : 0 < h} {k : Nat} {a b c : Coord m q} {x y u : User m} {r n : Nat}

def expand (i : Slot q) (t : Transcript (User m)) (read : Nat → Coord m q → User m) :
    Nat → Finset (Coord m q)
  | 0 => roster i t
  | n+1 =>
    let s := expand i t read n
    s ∪ s.image (fun a ↦ jump t a (read (n+1) a))

variable {read : Nat → Coord m q → User m}

theorem expand_mono (le : n ≤ r) : expand i t read n ⊆ expand i t read r := by
  induction le with
  | refl => exact Subset.rfl
  | step _ ih => exact ih.trans (by rw [expand]; exact subset_union_left)

theorem expand_card (n : Nat) :
    (expand i t read n).card ≤ (roster i t).card * 2^n := by
  induction n with
  | zero => simp [expand]
  | succ n ih =>
    rw [expand,pow_succ,← Nat.mul_assoc,Nat.mul_two]
    exact (card_union_le ..).trans (Nat.add_le_add ih (card_image_le.trans ih))

structure Schedule (i : Slot q) (t : Transcript (User m)) (r : Nat) where
  stage : Coord m q → Nat
  read : Nat → Coord m q → User m
  bounded : ∀ a, stage a ≤ r
  extendsStep : ∀ a b, Seen i t a → Step i t a b →
    stage a < stage b ∧ jump t a (read (stage b) a) = b

namespace Schedule

variable (D : Schedule i t r)

theorem covers (seen : Seen i t a) : a ∈ expand i t D.read (D.stage a) := by
  induction seen with
  | start on => exact expand_mono (Nat.zero_le (D.stage _)) (show _ ∈ expand i t D.read 0 from on)
  | @step a b prev edge ih =>
    obtain ⟨lt,eq⟩ := D.extendsStep a b prev edge
    cases val : D.stage b with
    | zero => omega
    | succ n =>
      rw [expand]
      exact mem_union_right _ (mem_image.mpr ⟨a,expand_mono (by omega : D.stage a ≤ n) ih,
        by rw [← val]; exact eq⟩)

theorem subset : reached i t ⊆ expand i t D.read r :=
  fun a ha ↦ expand_mono (D.bounded a) (D.covers (mem_reached.mp ha))

include D in
theorem card : (reached i t).card ≤ (members i t).card * 2^r :=
  ((card_le_card D.subset).trans (expand_card _)).trans (Nat.mul_le_mul_right _ card_image_le)

end Schedule

end Backtrack

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
