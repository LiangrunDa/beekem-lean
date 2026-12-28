module

public import Proofs.BeeKEM.Security.SelectLevelsIntervalLoad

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

open Registration

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z)
    (ok : S.Fast) (small : Negligible S.honestError)

include pm pq room ok

section
variable (J : IntervalBudget) (T : FlexCase P bits m q)
    (secure : WithRegistration S q reveal (fun _ : Unit ↦
      flexNear (EditBudget.fixed pq 0) (J.refs pm pq) (.full (fun _ ↦ 1)) S T))
include secure

theorem flex_interval_iff
    (few : SmallOn bits (flexMass hh S T (exceptFor (J.fits T.d)))) :
    UniformSmall (flexKI S hh T.player) ↔
      WindowSmall q (flexEvent hh S T (overdue T.d)) :=
  flex_registered_iff pm pq room ok (EditBudget.fixed pq 0) (J.refs pm pq)
    (.full (fun _ ↦ 1)) T secure (J.between pm pq _ T.d) few

theorem flex_interval_player
    (paid : flexSupports hh S T (J.fits T.d))
    (good : flexSupports hh S T (reviewed T.d)) :
    UniformSmall (flexKI S hh T.player) :=
  flex_registered_player pm pq room ok (EditBudget.fixed pq 0) (J.refs pm pq)
    (.full (fun _ ↦ 1)) T secure (J.between pm pq _ T.d)
    (small_on (flex_mass_zero hh S T paid)) (small_on (flex_mass_zero hh S T good))

end

section
variable (J : IntervalBudget) (A : RawCase P bits m q)
    (secure : WithRegistration S q reveal (fun _ : Unit ↦
      rawNear (EditBudget.fixed pq 0) (J.refs pm pq) (.full (fun _ ↦ 1)) S A))
    (extra : RandomBits.Unary.Root S.S S.T q S.e
      (nearRoot (EditBudget.fixed pq 0) (J.refs pm pq) (.full (fun _ ↦ 1)) S A))
include secure extra

theorem raw_interval_iff
    (few : SmallOn bits (rawMass hh S A (exceptFor (J.fits A.d)))) :
    UniformSmall (rawKI S hh A.player q) ↔
      WindowSmall q (rawEvent hh S A (overdue A.d)) :=
  raw_registered_iff pm pq room ok (EditBudget.fixed pq 0) (J.refs pm pq)
    (.full (fun _ ↦ 1)) A secure extra (J.between pm pq _ A.d) few

theorem raw_interval_player
    (paid : rawSupports hh S A (J.fits A.d))
    (good : rawSupports hh S A (reviewed A.d)) :
    UniformSmall (rawKI S hh A.player q) :=
  raw_registered_player pm pq room ok (EditBudget.fixed pq 0) (J.refs pm pq)
    (.full (fun _ ↦ 1)) A secure extra (J.between pm pq _ A.d)
    (small_on (raw_mass_zero hh S A paid)) (small_on (raw_mass_zero hh S A good))

end

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
