module

public import Proofs.BeeKEM.Security.SelectLevelsFoldDepartCharge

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

def quota (w n : Nat) := allowance w w (n * (w+1))

variable (run : Replay.RealLog q hh k t)
include run

section
variable (up : IsUpdate t.log (i.val+1))
include up

theorem estimate_rows (size : ∀ j ∈ visits i t, (members j t).card ≤ w+1)
    (few : (visits i t).card ≤ n) : estimate k i t ≤ (q+1)^(n*w) :=
  estimate_scope ((scope_rows run up size).trans (Nat.mul_le_mul_right w few))

theorem estimate_width (width : Width i t w r) (enough : depth i t ≤ d) :
    estimate k i t ≤ (q+1)^allowance w r d :=
  estimate_scope (scope_width run up width enough)

theorem scope_quota (size : (people i t).card ≤ w+1) (few : (departures i t).card ≤ n) :
    (scope i t).card ≤ quota w n :=
  scope_width run up (width_of_people run up size)
    ((depth_bound run up).trans (Nat.mul_le_mul few size))

theorem estimate_quota (size : (people i t).card ≤ w+1) (few : (departures i t).card ≤ n) :
    estimate k i t ≤ (q+1)^quota w n :=
  estimate_scope (scope_quota run up size few)

end

variable (hit : Screen.Accept k i.val t)
include hit

theorem price_estimate (full : Cuts.Full hh k i t) : Cuts.price hh k i t ≤ estimate k i t := by
  have sub := charges_cover run hit full
  have left : Cuts.initial hh i t ⊆ (charges k i t).toLeft :=
    fun _ ha ↦ mem_toLeft.mpr (sub (mem_erase.mpr ⟨by simp,mem_toLeft.mp ha⟩))
  have right : Cuts.old hh i t ⊆ (charges k i t).toRight := by
    intro j hj
    obtain ⟨ne,on⟩ := mem_erase.mp hj
    exact mem_toRight.mpr (sub (mem_erase.mpr
      ⟨fun eq ↦ ne (Sum.inr.inj eq),mem_toRight.mp on⟩))
  refine le_min (Nat.mul_le_mul (LayerCuts.fee_mono left (Subset.refl _))
    (LayerCuts.fee_mono right (Subset.refl _))) ?_
  have cheap : Cuts.edits hh k i t ≤ changes k i t :=
    Nat.add_le_add (min_le_min (card_le_card left) le_rfl)
      (min_le_min (card_le_card right) le_rfl)
  exact (Cuts.edits_bound run hit full).trans (Nat.pow_le_pow_right (Nat.succ_pos _) cheap)

theorem light_of_estimate {L : Nat} (paid : estimate k i t ≤ L) :
    Cuts.Full hh k i t ∧ Cuts.price hh k i t ≤ L ↔
      InitialClear k i t ∧ Disjoint (check k i t) (extra hh i t) := by
  rw [← check_iff run hit]
  exact ⟨And.left,fun full ↦ ⟨full,(price_estimate run hit full).trans paid⟩⟩

theorem light_of_empty {L : Nat} (paid : estimate k i t ≤ L) (none : check k i t = ∅) :
    Cuts.Full hh k i t ∧ Cuts.price hh k i t ≤ L ↔ InitialClear k i t := by
  simp [light_of_estimate run hit paid,none]

end Subview

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
