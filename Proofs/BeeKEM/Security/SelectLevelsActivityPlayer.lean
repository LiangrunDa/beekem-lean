module

public import Proofs.BeeKEM.Security.SelectLevelsActivityEvents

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

variable {R : Nat → Nat}

section
variable (T : FlexCase P bits m q) (lg : Cover.Logarithmic R)

noncomputable def flexTraffic (pm : PolyBound m) (pq : PolyBound q) (S : Setup P bits)
    (T : FlexCase P bits m q) (lg : Cover.Logarithmic R) :=
  flexNear (EditBudget.fixed pq 0) ((Traffic.budget lg).refs pm pq) (.full _) S T

theorem flex_traffic_close (sparse : ActiveSparse S)
    (tests : Checks S q (flexTraffic pm pq S T lg))
    (few : SmallOn bits (flexMass hh S T (exceptFor (Traffic.billed T.d R)))) :
    Residual.Close (totalFlex hh S T.player)
      (fun z k ↦ flexEvent hh S T (overdue T.d) z (clipped q z k)) :=
  flex_active_close pm pq room sparse ok (EditBudget.fixed pq 0)
    ((Traffic.budget lg).refs pm pq) (.full _) T tests
    (Traffic.between T.d pm pq lg) few

theorem flex_traffic_iff
    (secure : WithRegistration S q reveal (fun _ : Unit ↦ flexTraffic pm pq S T lg))
    (few : SmallOn bits (flexMass hh S T (exceptFor (Traffic.billed T.d R)))) :
    UniformSmall (flexKI S hh T.player) ↔ WindowSmall q (flexEvent hh S T (overdue T.d)) :=
  flex_registered_iff pm pq room ok (EditBudget.fixed pq 0) ((Traffic.budget lg).refs pm pq)
    (.full _) T secure (Traffic.between T.d pm pq lg) few

theorem flex_bounded_activity
    (secure : WithRegistration S q reveal (fun _ : Unit ↦ flexTraffic pm pq S T lg))
    (few : SmallOn bits (flexMass hh S T (exceptFor (Traffic.bounded T.d R)))) :
    UniformSmall (flexKI S hh T.player) := by
  have sparse := ((withRegistration_iff ok.bits).mp secure).2
  exact (flex_traffic_iff pm pq room ok T lg secure
    ((Traffic.bounded_billed T.d).flex_on pm pq room sparse T few)).mpr
    (flex_of_on T ((Traffic.reviewed T.d).flex_on pm pq room sparse T few))

theorem flex_activity
    (secure : WithRegistration S q reveal (fun _ : Unit ↦ flexTraffic pm pq S T lg))
    (yes : flexSupports hh S T (Traffic.basic T.d R)) :
    UniformSmall (flexKI S hh T.player) := by
  have sparse := ((withRegistration_iff ok.bits).mp secure).2
  exact flex_bounded_activity pm pq room ok T lg secure
    ((Traffic.basic_bounded T.d).flex_on pm pq room sparse T
      (small_on (flex_mass_zero hh S T yes)))

end

section
variable (A : RawCase P bits m q) (lg : Cover.Logarithmic R)

noncomputable def rawTraffic (pm : PolyBound m) (pq : PolyBound q) (S : Setup P bits)
    (A : RawCase P bits m q) (lg : Cover.Logarithmic R) :=
  rawNear (EditBudget.fixed pq 0) ((Traffic.budget lg).refs pm pq) (.full _) S A

noncomputable def trafficRoot (pm : PolyBound m) (pq : PolyBound q) (S : Setup P bits)
    (A : RawCase P bits m q) (lg : Cover.Logarithmic R) :=
  nearRoot (EditBudget.fixed pq 0) ((Traffic.budget lg).refs pm pq) (.full _) S A

theorem raw_traffic_close (sparse : ActiveSparse S)
    (tests : Checks S q (rawTraffic pm pq S A lg))
    (extra : RandomBits.Unary.Root S.S S.T q S.e (trafficRoot pm pq S A lg))
    (few : SmallOn bits (rawMass hh S A (exceptFor (Traffic.billed A.d R)))) :
    Residual.Close (totalRaw m q h hh S A.player)
      (fun z k ↦ rawEvent hh S A (overdue A.d) z (clipped q z k)) :=
  raw_active_close pm pq room sparse ok (EditBudget.fixed pq 0)
    ((Traffic.budget lg).refs pm pq) (.full _) A tests extra
    (Traffic.between A.d pm pq lg) few

theorem raw_traffic_iff
    (secure : WithRegistration S q reveal (fun _ : Unit ↦ rawTraffic pm pq S A lg))
    (extra : RandomBits.Unary.Root S.S S.T q S.e (trafficRoot pm pq S A lg))
    (few : SmallOn bits (rawMass hh S A (exceptFor (Traffic.billed A.d R)))) :
    UniformSmall (rawKI S hh A.player q) ↔ WindowSmall q (rawEvent hh S A (overdue A.d)) :=
  raw_registered_iff pm pq room ok (EditBudget.fixed pq 0) ((Traffic.budget lg).refs pm pq)
    (.full _) A secure extra (Traffic.between A.d pm pq lg) few

theorem raw_bounded_activity
    (secure : WithRegistration S q reveal (fun _ : Unit ↦ rawTraffic pm pq S A lg))
    (extra : RandomBits.Unary.Root S.S S.T q S.e (trafficRoot pm pq S A lg))
    (few : SmallOn bits (rawMass hh S A (exceptFor (Traffic.bounded A.d R)))) :
    UniformSmall (rawKI S hh A.player q) := by
  have sparse := ((withRegistration_iff ok.bits).mp secure).2
  exact (raw_traffic_iff pm pq room ok A lg secure extra
    ((Traffic.bounded_billed A.d).raw_on pm pq room sparse A few)).mpr
    (raw_of_on A ((Traffic.reviewed A.d).raw_on pm pq room sparse A few))

theorem raw_activity
    (secure : WithRegistration S q reveal (fun _ : Unit ↦ rawTraffic pm pq S A lg))
    (extra : RandomBits.Unary.Root S.S S.T q S.e (trafficRoot pm pq S A lg))
    (yes : rawSupports hh S A (Traffic.basic A.d R)) :
    UniformSmall (rawKI S hh A.player q) := by
  have sparse := ((withRegistration_iff ok.bits).mp secure).2
  exact raw_bounded_activity pm pq room ok A lg secure extra
    ((Traffic.basic_bounded A.d).raw_on pm pq room sparse A
      (small_on (raw_mass_zero hh S A yes)))

end

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
