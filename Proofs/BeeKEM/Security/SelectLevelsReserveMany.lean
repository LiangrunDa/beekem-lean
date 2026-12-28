module

public import Proofs.BeeKEM.Security.SelectLevelsReserveAuthors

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

namespace Disclosure

open Agreement
open Pinned (Schedule)

namespace Forecast

open Lottery.Retry (mean)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z)
    (pb : PolyBound bits) (ph : PolyBound h) (small : Negligible S.honestError)

include pm pq room

section
variable (one : FlexOne S m (expanded m q))
include one

theorem flex_options (p : FlexCase P bits m q → Lists m q)
    (fit : ∀ c, Feasible (p c)) (r : FlexCase P bits m q → Nat) :
    Target.FlexTest hh S m q ↔ ∀ T : FlexCase P bits m q, WindowSmall q (flexEvent hh S T (wrong T.d (p T) (r T))) := by
  constructor
  · intro all T
    exact (flex_wrong pm pq room one T (fit T) (r T)).mp (all _ _ T.fast T.before)
  intro tiny a σ B fast before
  let c : FlexCase P bits m q := ⟨σ,a,B,fast,before⟩
  exact (flex_wrong pm pq room one c (fit c) (r c)).mpr (tiny c)

theorem flex_over (r : Nat) :
    Target.FlexTest hh S m q ↔ ∀ T : FlexCase P bits m q, WindowSmall q (flexEvent hh S T (crowded T.d r)) := by
  simp only [← flex_crowd_eq]
  exact flex_options pm pq room one (fun _ ↦ zeros m q) (fun _ ↦ feasible_zero m q) (fun _ ↦ r)

include pb ph small in
theorem flex_many (r : Nat) :
    FlexAll hh S m q ↔ ∀ T : FlexCase P bits m q, WindowSmall q (flexEvent hh S T (crowded T.d r)) :=
  (Target.flex_all pm pb pq ph room small).trans (flex_over pm pq room one r)

theorem flex_early (T : FlexCase P bits m q) (r : Nat) (early : ∀ z, (T.d z).2.2.1.val+1 ≤ r) :
    UniformSmall (flexKI S hh T.player) := by
  apply flex_authors pm pq room one T r
  intro z k _ _ b ω hit
  let D := generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z)
  have log := Timing.actual_derived D k ω (fun _ ↦ b)
    (flexPlayer T.player 0 z (Derived.tags ω.1))
    (Derived.transform (S.enc z) (S.decode z))
  exact (congrArg Finset.card (Reserve.zero_exact log hit.2.2)).ge.trans
    ((Reserve.positive_ids log).trans (early z))

end

section
variable (one : RawOne S m (expanded m q))
include one

theorem raw_options (p : RawCase P bits m q → Lists m q)
    (fit : ∀ c, Feasible (p c)) (r : RawCase P bits m q → Nat) :
    Target.RawTest hh S m q ↔ ∀ A : RawCase P bits m q, WindowSmall q (rawEvent hh S A (wrong A.d (p A) (r A))) := by
  constructor
  · intro all A
    exact (raw_wrong pm pq room one A (fit A) (r A)).mp (all _ _ A.fast A.before)
  intro tiny a σ B fast before
  let c : RawCase P bits m q := ⟨σ,a,B,fast,before⟩
  exact (raw_wrong pm pq room one c (fit c) (r c)).mpr (tiny c)

theorem raw_over (r : Nat) :
    Target.RawTest hh S m q ↔ ∀ A : RawCase P bits m q, WindowSmall q (rawEvent hh S A (crowded A.d r)) := by
  simp only [← raw_crowd_eq]
  exact raw_options pm pq room one (fun _ ↦ zeros m q) (fun _ ↦ feasible_zero m q) (fun _ ↦ r)

include pb ph small in
theorem raw_many (r : Nat) :
    RawAll hh S m q ↔ ∀ A : RawCase P bits m q, WindowSmall q (rawEvent hh S A (crowded A.d r)) :=
  (Target.raw_all pm pb pq ph room small).trans (raw_over pm pq room one r)

theorem raw_early (A : RawCase P bits m q) (r : Nat) (early : ∀ z, (A.d z).2.2.1.val+1 ≤ r) :
    UniformSmall (rawKI S hh A.player q) := by
  apply raw_authors pm pq room one A r
  intro z k _ _ b ω hit
  let D := generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z)
  have log := Timing.actual_derived D k ω (fun _ ↦ b)
    (rawPlayer q A.player 0 z)
    Data.unchanged
  exact (congrArg Finset.card (Reserve.zero_exact log hit.2.2)).ge.trans
    ((Reserve.positive_ids log).trans (early z))

end

end Forecast

end Disclosure

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
