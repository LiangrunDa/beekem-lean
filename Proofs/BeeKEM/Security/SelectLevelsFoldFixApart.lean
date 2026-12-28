module

public import Proofs.BeeKEM.Security.SelectLevelsFoldFixPair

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

variable {s : Finset (User m)} {L H : Nat}

def keepers (i : Slot q) (t : Transcript (User m)) :=
  univ.filter fun x ↦ ∃ j : Slot q, last i t x = j.val+1

theorem keeper_iff : x ∈ keepers i t ↔ ∃ j : Slot q, last i t x = j.val+1 := by
  rw [keepers,mem_filter,and_iff_right (mem_univ _)]

theorem all_read :
    defects (fun _ _ ↦ false) k i t = keepers i t := by
  ext x
  rw [← not_iff_not,sound_at,keeper_iff,RightAt]
  simp

def Apart (R L H k : Nat) (i : Slot q) (t : Transcript (User m)) : Prop :=
  ∀ j, R < (defects (pairs (stock m q L) H j) k i t).card

theorem Apart.many (far : Apart R L H k i t) (pos : 0 < H) :
    R < (payers k i t).card ∧ R < (keepers i t).card := by
  have up := pairs_far far pos 0
  have down := pairs_far far pos (Fin.succ 0)
  rw [stock_top,all_skip] at up
  rw [stock_bot,all_read] at down
  exact ⟨up,down⟩

theorem Apart.rows (far : Apart R L H k i t) (pos : 0 < H)
    (log : Timing.Actual t.dag t.log) (hit : Screen.Accept k i.val t) (few : s.card ≤ R) :
    L < afterFee s k i t := by
  refine after_bound log hit ?_ few
  intro j
  have high := pairs_far far pos j.succ.succ
  rwa [stock_mask] at high

theorem Apart.names (far : Apart R L H k i t) (few : s.card ≤ R)
    (both : payers k i t ∩ keepers i t ⊆ s) :
    H < Separator.fee (payers k i t \ s) (keepers i t \ s) := by
  have high := pairs_bound (s := s) far 0 (Fin.succ 0) few
  rw [stock_top,all_skip,stock_bot,all_read] at high
  exact high both

theorem Apart.price (far : Apart R L H k i t) (pos : 0 < H)
    (log : Timing.Actual t.dag t.log) (hit : Screen.Accept k i.val t) :
    L < FilterBook.price k i t := by
  rw [← fee_empty]
  exact far.rows pos log hit (Nat.zero_le _)

end Storage

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
