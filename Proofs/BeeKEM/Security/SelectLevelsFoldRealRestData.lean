module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRealRestKI

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single

variable {P : Suite} {n m q h : Nat} {U R σ Ω : Type} {d j k u v : Nat}
    {t r : Transcript (User m)} {i : Slot q} {hh : 0 < h}

open Cost (ViewBound scanBound scan_poly)
open Wide.Select.Meter (first_steps first_value)
open Storage (rows)
variable {N : Nat}

open Storage.Many (Follows)
open OperationTrace (Same)
open Adaptive (Policy)

namespace Native

open Finset
open TracePlan (chosen required mem_chosen)
open Exposure (revealed)
open Neighborhood (Coord)
open Cuts

namespace Pricing

theorem needed (hh : 0 < h) (ok : present h i t) (a : Coord m q) :
    (necessary hh i t a).value = true ↔ a ∈ chosen (required hh i t) := by
  obtain ⟨small,feasible⟩ := ready hh ok
  simp only [necessary,Charge.scan_value _ hh t small,decide_eq_true_eq,ne_eq,pick_full hh,
    feasible,true_and,omit_iff,not_not]

theorem read (hh : 0 < h) (ok : present h i t) :
    (Cuts.read hh k i t).value = data hh k i t := by
  simp only [Cuts.read,data,Cuts.initial,Cuts.old]
  congr 1
  · ext b
    rw [gathered,needed hh ok,mem_toLeft]
  · ext b
    rw [gathered,forbidden_iff,Exposure.revealed_iff,LeafChoice.mem_blocked (q := q) (h := h)]
    rfl
  · ext j
    simp only [mem_erase,gathered,needed hh ok,mem_toRight]
  · ext j
    rw [mem_filter,gathered,forbidden_iff,held_iff]

theorem exposed (sim : Follows t r) (a : Coord m q) :
    a ∈ revealed q k t ↔ a ∈ revealed q k r := by
  refine not_iff_not.mp ?_
  rw [← one_iff,← one_iff,Phase.outsideWallet_iff sim.edits]

theorem same (hh : 0 < h) (sim : Follows t r) :
    data hh k i t = data hh k i r := by
  have x : Same t r := ⟨sim.dag.symm,Phase.events sim.edits⟩
  have eq : LeafChoice.blocked k t = LeafChoice.blocked k r := by
    ext b
    have rel := exposed (k := k) sim (Sum.inl (β := Slot q) b)
    rw [Exposure.revealed_iff,Exposure.revealed_iff] at rel
    rw [LeafChoice.mem_blocked (q := q) (h := h),LeafChoice.mem_blocked (q := q) (h := h)]
    exact rel
  have oldEq : held k i t = held k i r := by
    ext j
    rw [held_iff,held_iff,exposed sim]
  simp only [data,Cuts.initial,Cuts.old,x.required hh,eq,oldEq]

theorem full (hh : 0 < h) (sim : Follows t r) : Full hh k i t ↔ Full hh k i r := by
  have x : Same t r := ⟨sim.dag.symm,Phase.events sim.edits⟩
  rw [Full,Full,TracePlan.full_iff hh,TracePlan.full_iff hh,x.feasible,x.required hh,
    Phase.outsideWallet_iff sim.edits]

end Pricing

end Native

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
