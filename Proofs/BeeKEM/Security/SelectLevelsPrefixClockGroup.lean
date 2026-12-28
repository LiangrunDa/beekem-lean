module

public import Proofs.BeeKEM.Security.SelectLevelsPrefixClockFail

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Groups

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open PrefixClock

variable {hh : 0 < h} {K : Keys P} {e : P.SK ↪ Bits n}
    {f : Transform (Draw P m q h) n} {k : Nat} {A : Derived.Tagged P n m q} {i : Slot q}
variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

variable {S : Sources P Unit}
variable (limit : ∀ tags, Game.QueryBound (A tags) (q+1)) (room : Nat.clog 2 (q+2) < h)

include limit room in
theorem prefix_of_clear (ok : Check hh K e f k A i S (fun t ↦ Clear k (i.val+1) t.log)) :
    (prefixPlan m h i).Covers hh K e f k A i S := by
  refine ⟨fun _ ↦ by simp [prefixPlan,Profile.through], ok.mono fun x cond y hit ↦ ?_⟩
  have lim := limit (Derived.tags x)
  apply (Evidence.actual_valid hh K e f k x y (fun _ ↦ false) _ lim room
    (HeaderLog.equalities_faithful (table x))).mpr
  exact ⟨Profile.through_sources i (allocated_derived hh K e f k x y _ _ lim room),
    (through_iff hh).mpr (cond y hit)⟩

theorem clock_of_stable (ok : Check hh K e f k A i S (PrefixClock.Stable i)) :
    Check hh K e f k A i S (fun t ↦ Clear k (i.val+1) t.log) := by
  refine ok.mono fun x cond y hit ↦ ?_
  exact PrefixClock.Stable.clear (Timing.entries_derived (generate m q h hh K e) k (x,y)
    (fun _ ↦ false) (A (Derived.tags x)) f) hit (cond y hit)

theorem clock_of_received (ok : Check hh K e f k A i S (Received i)) :
    Check hh K e f k A i S (fun t ↦ Clear k (i.val+1) t.log) := by
  refine ok.mono fun x cond y hit ↦ ?_
  exact clear_of_received (Timing.actual_derived (generate m q h hh K e) k (x,y)
    (fun _ ↦ false) (A (Derived.tags x)) f) hit (cond y hit)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Groups
