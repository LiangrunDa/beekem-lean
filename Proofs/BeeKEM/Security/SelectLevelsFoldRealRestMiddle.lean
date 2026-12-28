module

public import Mathlib.Data.Nat.Choose.Vandermonde
public import Proofs.BeeKEM.Security.SelectLevelsFoldRealRestFees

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

open OperationTrace (middle)

theorem product (a b c d : Nat) :
    (a+b).choose a * (c+d).choose c ≤ ((a+b)+(c+d)).choose (a+c) := by
  rw [Nat.add_choose_eq (a+b) (c+d) (a+c)]
  exact single_le_sum (f := fun p : Nat × Nat ↦ (a+b).choose p.1 * (c+d).choose p.2)
    (fun _ _ ↦ Nat.zero_le _) (show (a,c) ∈ antidiagonal (a+c) from mem_antidiagonal.mpr rfl)

theorem price_le (le : Cuts.total hh k i t ≤ N) : price hh k i t ≤ middle N :=
  (product _ _ _ _).trans ((Nat.choose_le_choose _ le).trans (Nat.choose_le_middle ..))

theorem touched (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t)
    (full : Full hh k i t) : price hh k i t ≤ middle (Cover.touched i t.log).card :=
  price_le (total_le run hit full)

theorem short (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t)
    (full : Full hh k i t) : price hh k i t ≤ middle (q-1) :=
  price_le ((total_le run hit full).trans (Density.touched_bound run hit))

theorem early (hh : 0 < h) (full : Full hh k i t) :
    price hh k i t ≤ middle (m+1+i.val) := by
  have ready := ((TracePlan.full_iff hh).mp full).1
  have first : (Cuts.initial hh i t ∪ LeafChoice.blocked k t).card ≤ m+1 :=
    (card_le_univ _).trans (Fintype.card_fin _).le
  have rows : Cuts.old hh i t ∪ held k i t ⊆ Iio i := by
    intro j mem
    rcases mem_union.mp mem with on|no
    · obtain ⟨ne,yes⟩ := mem_erase.mp on
      exact mem_Iio.mpr (lt_of_le_of_ne (OperationTrace.required_le hh ready
        (mem_chosen.mp (mem_toRight.mp yes))) ne)
    exact mem_Iio.mpr ((held_iff k i t j).mp no).2
  apply price_le
  rw [Cuts.total,← card_union_of_disjoint full.initial_clear,← card_union_of_disjoint full.row_clear]
  exact Nat.add_le_add first ((card_le_card rows).trans (Fin.card_Iio _).le)

end Pricing

end Native

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
