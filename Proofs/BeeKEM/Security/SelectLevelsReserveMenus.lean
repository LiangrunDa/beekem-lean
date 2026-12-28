module

public import Proofs.BeeKEM.Security.SelectLevelsReserveResidual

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

theorem flex_test (E : FlexCase P bits m q → Menus m q) (few : ∀ T, Short (E T)) :
    Target.FlexTest hh S m q ↔ ∀ T : FlexCase P bits m q, WindowSmall q (flexRest hh S T.d T.player (E T)) := by
  constructor
  · intro all T
    exact (flex_iff pm pq room one T (few T)).mp (all _ _ T.fast T.before)
  intro tiny a σ B fast before
  let c : FlexCase P bits m q := ⟨σ,a,B,fast,before⟩
  exact (flex_iff pm pq room one c (few c)).mpr (tiny c)

include pb ph small in
theorem flex_all (E : FlexCase P bits m q → Menus m q) (few : ∀ T, Short (E T)) :
    FlexAll hh S m q ↔ ∀ T : FlexCase P bits m q, WindowSmall q (flexRest hh S T.d T.player (E T)) :=
  (Target.flex_all pm pb pq ph room small).trans (flex_test pm pq room one E few)

theorem flex_full (few : PolyBound (fun z ↦ (q z+2)^(m z+1))) : Target.FlexTest hh S m q := by
  apply (flex_test pm pq room one (fun _ _ ↦ Finset.univ) (fun _ ↦ ?_)).mpr
  · intro T
    exact ⟨_,Negligible.zero,fun z k _ _ ↦ by simp [flex_empty]⟩
  simpa only [Short,Finset.card_univ,Reserve.plans] using few

include pb ph small in
theorem flex_secure (few : PolyBound (fun z ↦ (q z+2)^(m z+1))) : FlexAll hh S m q :=
  (Target.flex_all pm pb pq ph room small).mpr (flex_full pm pq room one few)

end

section
variable (one : RawOne S m (expanded m q))
include one

theorem raw_test (E : RawCase P bits m q → Menus m q) (few : ∀ A, Short (E A)) :
    Target.RawTest hh S m q ↔ ∀ A : RawCase P bits m q, WindowSmall q (rawRest hh S A.d A.player (E A)) := by
  constructor
  · intro all A
    exact (raw_iff pm pq room one A (few A)).mp (all _ _ A.fast A.before)
  intro tiny a σ B fast before
  let c : RawCase P bits m q := ⟨σ,a,B,fast,before⟩
  exact (raw_iff pm pq room one c (few c)).mpr (tiny c)

include pb ph small in
theorem raw_all (E : RawCase P bits m q → Menus m q) (few : ∀ A, Short (E A)) :
    RawAll hh S m q ↔ ∀ A : RawCase P bits m q, WindowSmall q (rawRest hh S A.d A.player (E A)) :=
  (Target.raw_all pm pb pq ph room small).trans (raw_test pm pq room one E few)

theorem raw_full (few : PolyBound (fun z ↦ (q z+2)^(m z+1))) : Target.RawTest hh S m q := by
  apply (raw_test pm pq room one (fun _ _ ↦ Finset.univ) (fun _ ↦ ?_)).mpr
  · intro A
    exact ⟨_,Negligible.zero,fun z k _ _ ↦ by simp [raw_empty]⟩
  simpa only [Short,Finset.card_univ,Reserve.plans] using few

include pb ph small in
theorem raw_secure (few : PolyBound (fun z ↦ (q z+2)^(m z+1))) : RawAll hh S m q :=
  (Target.raw_all pm pb pq ph room small).mpr (raw_full pm pq room one few)

end

end Forecast

end Disclosure

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
