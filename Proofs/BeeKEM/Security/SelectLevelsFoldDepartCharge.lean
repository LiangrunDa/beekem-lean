module

public import Proofs.BeeKEM.Security.SelectLevelsFoldDepartVisits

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

open Online

noncomputable def check (k : Nat) (i : Slot q) (t : Transcript (User m)) :=
  stop k i t ∩ scope i t

noncomputable def charges (k : Nat) (i : Slot q) (t : Transcript (User m)) :=
  bill k i t ∩ scope i t

noncomputable def quote (k : Nat) (i : Slot q) (t : Transcript (User m)) :=
  Separator.fee (charges k i t).toLeft (LeafChoice.blocked k t) *
    Separator.fee (charges k i t).toRight (Cuts.held k i t)

noncomputable def changes (k : Nat) (i : Slot q) (t : Transcript (User m)) :=
  min (charges k i t).toLeft.card (LeafChoice.blocked k t).card +
    min (charges k i t).toRight.card (Cuts.held k i t).card

noncomputable def estimate (k : Nat) (i : Slot q) (t : Transcript (User m)) :=
  min (quote k i t) ((q+1)^changes k i t)

theorem check_stop : check k i t ⊆ stop k i t := inter_subset_left

theorem charges_bill : charges k i t ⊆ bill k i t := inter_subset_left

theorem charges_scope : charges k i t ⊆ scope i t := inter_subset_right

theorem changes_le : changes k i t ≤ (charges k i t).card :=
  (Nat.add_le_add (min_le_left _ _) (min_le_left _ _)).trans_eq
    (card_toLeft_add_card_toRight ..)

theorem quote_le : quote k i t ≤ cost k i t := by
  refine Nat.mul_le_mul (LayerCuts.fee_mono ?_ (Subset.refl _))
    (LayerCuts.fee_mono ?_ (Subset.refl _))
  · exact fun _ ha ↦ mem_toLeft.mpr (charges_bill (mem_toLeft.mp ha))
  exact fun _ ha ↦ mem_toRight.mpr (charges_bill (mem_toRight.mp ha))

theorem estimate_card (size : (charges k i t).card ≤ d) :
    estimate k i t ≤ (q+1)^d :=
  (min_le_right _ _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (changes_le.trans size))

theorem estimate_scope (size : (scope i t).card ≤ d) :
    estimate k i t ≤ (q+1)^d :=
  estimate_card ((card_le_card charges_scope).trans size)

theorem Fits.estimate_le {L : Nat} (paid : Fits k L i t) : estimate k i t ≤ L := by
  rcases paid with cheap|⟨d,size,le⟩
  · exact (min_le_left _ _).trans (quote_le.trans cheap)
  exact (estimate_card ((card_le_card charges_bill).trans size)).trans le

variable (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t)
include run hit

theorem check_iff : Cuts.Full hh k i t ↔
    InitialClear k i t ∧ Disjoint (check k i t) (extra hh i t) := by
  rw [stop_iff run hit]
  refine and_congr_right fun _ ↦ ⟨fun free ↦ free.mono_left check_stop,fun free ↦ ?_⟩
  rw [disjoint_left] at free ⊢
  intro a reject on
  obtain ⟨need,out⟩ := mem_sdiff.mp on
  have seen : a ∈ scope i t := scope_cover run hit.2.2 (mem_erase.mpr
    ⟨fun eq ↦ out (eq ▸ self_roster run hit.2.2),need⟩)
  exact free (mem_inter.mpr ⟨reject,seen⟩) on

theorem charges_cover (full : Cuts.Full hh k i t) :
    (chosen (required hh i t)).erase (.inr i) ⊆ charges k i t :=
  subset_inter (charged run hit full) (scope_cover run hit.2.2)

end Subview

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
