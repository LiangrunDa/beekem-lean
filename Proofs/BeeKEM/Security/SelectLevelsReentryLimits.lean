module

public import Proofs.BeeKEM.Security.SelectLevelsReentryEligible

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (clipped clipped_le clipped_pos)
open Varying (height poly_height)

namespace Prefixes

open Reentry (Eligible OrderedCase Small)

def rowBounds (d : Target.Selectors m q) (J : Limits) : PublicEvent m :=
  fun z k t ↦ Shapes.needs d z k t →
    Eligible (Varying.positive q z) k (J.orders.amount z) (J.rows.amount z) (d z).2.2.1 t

def orderedBounds (d : Target.Selectors m q) (J : Limits) : PublicEvent m :=
  fun z k t ↦ Shapes.needs d z k t →
    OrderedCase (Varying.positive q z) k (J.orders.amount z) (J.rows.amount z) (d z).2.2.1 t

def splitCounts (d : Target.Selectors m q) (r a b : Nat) : PublicEvent m :=
  fun z k t ↦ Shapes.needs d z k t →
    Small (Varying.positive q z) k r (z^a) (z^b) (d z).2.2.1 t

def splitPrice (pm : PolyBound m) (r a b : Nat) : Limits :=
  ⟨(price pm r a).orders,multiply (Exclusion.scale a)
    (Exclusion.scale b).poly (Exclusion.scale b).pos⟩

variable (d : Target.Selectors m q) (J : Limits)

theorem row_bounds_sub :
    RealSub q (exceptFor (safe d J)) (exceptFor (rowBounds d J)) :=
  fun _ _ _ _ _ run bad ok ↦ bad fun need ↦ Reentry.eligible_enough run need.1 (ok need)

theorem ordered_bounds_sub :
    RealSub q (exceptFor (safe d J)) (exceptFor (orderedBounds d J)) := by
  intro z k pos le t run bad ok
  apply row_bounds_sub d J z k pos le t run bad
  exact fun need ↦ Reentry.ordered_eligible run need.1 (ok need)

theorem split_counts_sub (pm : PolyBound m) (r a b : Nat) :
    RealSub q (exceptFor (safe d (splitPrice pm r a b))) (exceptFor (splitCounts d r a b)) := by
  intro z k pos le t run bad ok
  apply ordered_bounds_sub d (splitPrice pm r a b) z k pos le t run bad
  exact fun need ↦ Reentry.small_roster (ok need)

end Prefixes

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
