module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSpanWidth

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

open Neighborhood (Coord)
open TracePlan

namespace Subview

variable {i j l : Slot q} {t : Transcript (User m)} {hh : 0 < h} {k : Nat}
    {a : Coord m q} {x b : User m} {c e d r w n : Nat}

open Online Backtrack

noncomputable def bill (k : Nat) (i : Slot q) (t : Transcript (User m)) :=
  (Backtrack.usable k i t).erase (.inr i) ∩ gathered i t

noncomputable def stop (k : Nat) (i : Slot q) (t : Transcript (User m)) :=
  frontier k i t ∩ gathered i t

theorem stop_sub : stop k i t ⊆ frontier k i t := inter_subset_left

theorem bill_sub : bill k i t ⊆ Backtrack.usable k i t :=
  inter_subset_left.trans (erase_subset ..)

theorem bill_stop : Disjoint (bill k i t) (stop k i t) :=
  stops.symm.mono bill_sub stop_sub

theorem bill_bound : (bill k i t).card ≤ (gathered i t).card :=
  card_le_card inter_subset_right

variable (run : Replay.RealLog q hh k t)
include run

theorem extra_sub (up : IsUpdate t.log (i.val+1)) : extra hh i t ⊆ gathered i t := by
  intro a ha
  obtain ⟨need,out⟩ := mem_sdiff.mp ha
  exact cover run up (mem_erase.mpr ⟨fun eq ↦ out (eq ▸ self_roster run up),need⟩)

variable (hit : Screen.Accept k i.val t)
include hit

theorem stop_iff : Cuts.Full hh k i t ↔
    InitialClear k i t ∧ Disjoint (stop k i t) (extra hh i t) := by
  rw [frontier_iff run hit]
  exact and_congr_right fun _ ↦ ⟨fun free ↦ free.mono_left stop_sub,fun free ↦
    disjoint_left.mpr fun _ bad on ↦
      disjoint_left.mp free (mem_inter.mpr ⟨bad,extra_sub run hit.2.2 on⟩) on⟩

theorem empty (none : stop k i t = ∅) : Cuts.Full hh k i t ↔ InitialClear k i t := by
  simp [stop_iff run hit,none]

theorem charged (full : Cuts.Full hh k i t) :
    (chosen (required hh i t)).erase (.inr i) ⊆ bill k i t := by
  intro a ha
  exact mem_inter.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp ha).1,
    (full_usable run hit).mp full (mem_erase.mp ha).2⟩,
    cover run hit.2.2 ha⟩

theorem coord_bound (full : Cuts.Full hh k i t) :
    (Cuts.initial hh i t).card + (Cuts.old hh i t).card ≤ (bill k i t).card := by
  apply Nat.le_of_succ_le_succ
  rw [Nat.succ_eq_add_one,Cuts.coords_card,← card_erase_add_one (mem_toRight.mp (LeafChoice.self_row hh i t))]
  exact Nat.succ_le_succ (card_le_card (charged run hit full))

theorem width_bound (width : Width i t w r) (depth : (omissions i t).card ≤ d)
    (full : Cuts.Full hh k i t) :
    (Cuts.initial hh i t).card + (Cuts.old hh i t).card ≤ allowance w r d :=
  (coord_bound run hit full).trans
    (bill_bound.trans (gathered_bound run hit.2.2 width depth))

end Subview

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
