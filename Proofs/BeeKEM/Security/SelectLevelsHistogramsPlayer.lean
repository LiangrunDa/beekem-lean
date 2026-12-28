module

public import Proofs.BeeKEM.Security.SelectLevelsHistogramsEvents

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

open Attention (noEdit)

section
variable (T : FlexCase P bits m q)

noncomputable def flexHistogram (pm : PolyBound m) (pq : PolyBound q) (S : Setup P bits)
    (T : FlexCase P bits m q) (J : IntervalBudget) :=
  flexNear (EditBudget.fixed pq 0) (HistBooks.refs pm pq (HistBooks.scale pq J)) noEdit S T

theorem flex_histogram_iff (J : IntervalBudget)
    (secure : WithRegistration S q reveal (fun _ : Unit ↦ flexHistogram pm pq S T J))
    (few : SmallOn bits (flexMass hh S T (exceptFor (HistBooks.paid T.d J)))) :
    UniformSmall (flexKI S hh T.player) ↔ WindowSmall q (flexEvent hh S T (overdue T.d)) :=
  flex_registered_iff pm pq room ok (EditBudget.fixed pq 0) (HistBooks.refs pm pq (HistBooks.scale pq J))
    noEdit T secure (HistBooks.between pm pq J T.d) few

theorem flex_histograms (J : IntervalBudget)
    (secure : WithRegistration S q reveal (fun _ : Unit ↦ flexHistogram pm pq S T J))
    (few : SmallOn bits (flexMass hh S T (exceptFor (HistBooks.safe T.d J)))) :
    UniformSmall (flexKI S hh T.player) := by
  have sparse := ((withRegistration_iff ok.bits).mp secure).2
  exact (flex_histogram_iff pm pq room ok T J secure
    ((HistBooks.paid_sub J T.d).flex_on pm pq room sparse T few)).mpr
    (flex_of_on T ((HistBooks.late_sub J T.d).flex_on pm pq room sparse T few))

theorem flex_histogram_bounded (a r : Nat) (J : IntervalBudget)
    (secure : WithRegistration S q reveal (fun _ : Unit ↦ flexHistogram pm pq S T (HistBooks.fixed pm pq a r J)))
    (yes : flexSupports hh S T (HistBooks.bounded T.d a r J)) :
    UniformSmall (flexKI S hh T.player) := by
  have sparse := ((withRegistration_iff ok.bits).mp secure).2
  exact flex_histograms pm pq room ok T (HistBooks.fixed pm pq a r J) secure
    ((HistBooks.bounded_sub pm pq J T.d a r).flex_on pm pq room sparse T
      (small_on (flex_mass_zero hh S T yes)))

end

section
variable (A : RawCase P bits m q)

noncomputable def rawHistogram (pm : PolyBound m) (pq : PolyBound q) (S : Setup P bits)
    (A : RawCase P bits m q) (J : IntervalBudget) :=
  rawNear (EditBudget.fixed pq 0) (HistBooks.refs pm pq (HistBooks.scale pq J)) noEdit S A

noncomputable def histogramRoot (pm : PolyBound m) (pq : PolyBound q) (S : Setup P bits)
    (A : RawCase P bits m q) (J : IntervalBudget) :=
  nearRoot (EditBudget.fixed pq 0) (HistBooks.refs pm pq (HistBooks.scale pq J)) noEdit S A

theorem raw_histogram_iff (J : IntervalBudget)
    (secure : WithRegistration S q reveal (fun _ : Unit ↦ rawHistogram pm pq S A J))
    (extra : RandomBits.Unary.Root S.S S.T q S.e (histogramRoot pm pq S A J))
    (few : SmallOn bits (rawMass hh S A (exceptFor (HistBooks.paid A.d J)))) :
    UniformSmall (rawKI S hh A.player q) ↔ WindowSmall q (rawEvent hh S A (overdue A.d)) :=
  raw_registered_iff pm pq room ok (EditBudget.fixed pq 0) (HistBooks.refs pm pq (HistBooks.scale pq J))
    noEdit A secure extra (HistBooks.between pm pq J A.d) few

theorem raw_histograms (J : IntervalBudget)
    (secure : WithRegistration S q reveal (fun _ : Unit ↦ rawHistogram pm pq S A J))
    (extra : RandomBits.Unary.Root S.S S.T q S.e (histogramRoot pm pq S A J))
    (few : SmallOn bits (rawMass hh S A (exceptFor (HistBooks.safe A.d J)))) :
    UniformSmall (rawKI S hh A.player q) := by
  have sparse := ((withRegistration_iff ok.bits).mp secure).2
  exact (raw_histogram_iff pm pq room ok A J secure extra
    ((HistBooks.paid_sub J A.d).raw_on pm pq room sparse A few)).mpr
    (raw_of_on A ((HistBooks.late_sub J A.d).raw_on pm pq room sparse A few))

theorem raw_histogram_bounded (a r : Nat) (J : IntervalBudget)
    (secure : WithRegistration S q reveal (fun _ : Unit ↦ rawHistogram pm pq S A (HistBooks.fixed pm pq a r J)))
    (extra : RandomBits.Unary.Root S.S S.T q S.e (histogramRoot pm pq S A (HistBooks.fixed pm pq a r J)))
    (yes : rawSupports hh S A (HistBooks.bounded A.d a r J)) :
    UniformSmall (rawKI S hh A.player q) := by
  have sparse := ((withRegistration_iff ok.bits).mp secure).2
  exact raw_histograms pm pq room ok A (HistBooks.fixed pm pq a r J) secure extra
    ((HistBooks.bounded_sub pm pq J A.d a r).raw_on pm pq room sparse A
      (small_on (raw_mass_zero hh S A yes)))

end

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
