module

public import Proofs.BeeKEM.Security.SelectLevelsReentryWallet
public import Proofs.BeeKEM.Security.SelectLevelsExposureFee

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

open TracePlan (chosen mem_chosen required roster extra Ordered)
open LeafChoice (initialCosts rowCosts price blocked)
open Exposure (fee)
open Strata (above)
open Cover (touched)

namespace Reentry

variable {hh : 0 < h} {i : Slot q} {k : Nat} {t : Transcript (User m)}

theorem row_costs_one :
    rowCosts (Evidence.byLog q h k t) (required hh i t) i t true =
      (fee k i t).toRight ∪ above hh i t 1 := by
  ext j
  simp only [rowCosts,mem_filter,↓reduceIte,mem_union,fee,mem_toRight,mem_inter,
    Exposure.revealed_iff,Strata.above,Lineage.higher,← and_or_left]
  rfl

def cost (hh : 0 < h) (k : Nat) (i : Slot q) (t : Transcript (User m))
    (A : Finset (Neighborhood.Coord m q)) :=
  min A.toLeft.card (blocked k t).card +
  min (A.toRight.erase i).card ((fee k i t).toRight.card + (above hh i t 1).card)

end Reentry

namespace Replay.RealLog

open Nearby (active mem_active)
open Reentry (cost)

variable {hh : 0 < h} {i : Slot q} {k : Nat} {t : Transcript (User m)}
    (run : RealLog q hh k t) (up : IsUpdate t.log (i.val+1))
include run up

theorem active_touched : active i (required hh i t) ⊆ touched i t.log := by
  cases run with
  | mk K e f x y w B limit room inj =>
    rw [TracePlan.required_eq hh K e f k i x y w B limit room inj up]
    exact (Nearby.inside_roster hh K e f k i x y w B limit room inj up).trans
      (Nearby.necessary_touched ..)

theorem initial_costs_zero :
    initialCosts (Evidence.byLog q h k t) (required hh i t) i t false =
      (chosen (required hh i t)).toLeft := by
  ext b
  simp only [initialCosts,mem_filter,mem_toLeft,Bool.false_eq_true,↓reduceIte,mem_chosen]
  exact and_iff_right_of_imp fun on ↦ run.active_touched up (mem_active.mpr ⟨by simp,on⟩)

theorem row_costs_zero :
    rowCosts (Evidence.byLog q h k t) (required hh i t) i t false =
      (chosen (required hh i t)).toRight.erase i := by
  refine Subset.antisymm (LeafChoice.positive_subset ..) ?_
  intro j mem
  obtain ⟨ne,live⟩ := mem_erase.mp mem
  have on := mem_chosen.mp (mem_toRight.mp live)
  refine mem_filter.mpr ⟨mem_toRight.mpr (run.active_touched up
    (mem_active.mpr ⟨fun eq ↦ ne (Sum.inr.inj eq),on⟩)),?_⟩
  exact (of_decide_eq_true on : 0 < (required hh i t).keep j)

variable (full : (Evidence.byLog q h k t).optimal.keep i = h)
include full

theorem price_chosen : price hh k i t = cost hh k i t (chosen (required hh i t)) := by
  have sep : Disjoint (fee k i t).toRight (above hh i t 1) := by
    rw [Exposure.fee_right run]
    exact Strata.separate_rows run full hh
  simp only [price,LeafChoice.least]
  rw [run.initial_costs_zero up,
    LeafChoice.initial_true,run.row_costs_zero up,Reentry.row_costs_one,
    card_union_of_disjoint sep,cost]

theorem price_ordered (order : Ordered i t) :
    price hh k i t = cost hh k i t (roster i t) := by
  rw [run.price_chosen up full,run.ordered_roster up order]

end Replay.RealLog

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
