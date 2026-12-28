module

public import Proofs.BeeKEM.Security.SelectLevelsSplitRowsLog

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

open Prefixes (Limits)
open Attention (noEdit)

section
variable (T : FlexCase P bits m q)

noncomputable def flexPrefixes (pm : PolyBound m) (pq : PolyBound q) (S : Setup P bits)
    (T : FlexCase P bits m q) (J : Limits) :=
  flexNear (EditBudget.fixed pq 0) (Prefixes.refs pm pq J) noEdit S T

theorem flex_prefix_iff (J : Limits)
    (secure : WithRegistration S q reveal (fun _ : Unit ↦ flexPrefixes pm pq S T J))
    (few : SmallOn bits (flexMass hh S T (exceptFor (Prefixes.paid T.d J)))) :
    UniformSmall (flexKI S hh T.player) ↔ WindowSmall q (flexEvent hh S T (overdue T.d)) :=
  flex_registered_iff pm pq room ok (EditBudget.fixed pq 0) (Prefixes.refs pm pq J)
    noEdit T secure (Prefixes.between pm pq J T.d) few

theorem flex_prefixes (J : Limits)
    (secure : WithRegistration S q reveal (fun _ : Unit ↦ flexPrefixes pm pq S T J))
    (few : SmallOn bits (flexMass hh S T (exceptFor (Prefixes.safe T.d J)))) :
    UniformSmall (flexKI S hh T.player) := by
  have sparse := ((withRegistration_iff ok.bits).mp secure).2
  exact (flex_prefix_iff pm pq room ok T J secure
    ((Prefixes.paid_sub J T.d).flex_on pm pq room sparse T few)).mpr
    (flex_of_on T ((Prefixes.late_sub J T.d).flex_on pm pq room sparse T few))

theorem flex_prefix_counts (r a : Nat)
    (secure : WithRegistration S q reveal (fun _ : Unit ↦ flexPrefixes pm pq S T (Prefixes.price pm r a)))
    (yes : flexSupports hh S T (Prefixes.counts T.d r a)) :
    UniformSmall (flexKI S hh T.player) := by
  have sparse := ((withRegistration_iff ok.bits).mp secure).2
  exact flex_prefixes pm pq room ok T (Prefixes.price pm r a) secure
    ((Prefixes.counts_sub pm T.d r a).flex_on pm pq room sparse T
      (small_on (flex_mass_zero hh S T yes)))

end

section
variable (A : RawCase P bits m q)

noncomputable def rawPrefixes (pm : PolyBound m) (pq : PolyBound q) (S : Setup P bits)
    (A : RawCase P bits m q) (J : Limits) :=
  rawNear (EditBudget.fixed pq 0) (Prefixes.refs pm pq J) noEdit S A

noncomputable def prefixRoot (pm : PolyBound m) (pq : PolyBound q) (S : Setup P bits)
    (A : RawCase P bits m q) (J : Limits) :=
  nearRoot (EditBudget.fixed pq 0) (Prefixes.refs pm pq J) noEdit S A

theorem raw_prefix_iff (J : Limits)
    (secure : WithRegistration S q reveal (fun _ : Unit ↦ rawPrefixes pm pq S A J))
    (extra : RandomBits.Unary.Root S.S S.T q S.e (prefixRoot pm pq S A J))
    (few : SmallOn bits (rawMass hh S A (exceptFor (Prefixes.paid A.d J)))) :
    UniformSmall (rawKI S hh A.player q) ↔ WindowSmall q (rawEvent hh S A (overdue A.d)) :=
  raw_registered_iff pm pq room ok (EditBudget.fixed pq 0) (Prefixes.refs pm pq J)
    noEdit A secure extra (Prefixes.between pm pq J A.d) few

theorem raw_prefixes (J : Limits)
    (secure : WithRegistration S q reveal (fun _ : Unit ↦ rawPrefixes pm pq S A J))
    (extra : RandomBits.Unary.Root S.S S.T q S.e (prefixRoot pm pq S A J))
    (few : SmallOn bits (rawMass hh S A (exceptFor (Prefixes.safe A.d J)))) :
    UniformSmall (rawKI S hh A.player q) := by
  have sparse := ((withRegistration_iff ok.bits).mp secure).2
  exact (raw_prefix_iff pm pq room ok A J secure extra
    ((Prefixes.paid_sub J A.d).raw_on pm pq room sparse A few)).mpr
    (raw_of_on A ((Prefixes.late_sub J A.d).raw_on pm pq room sparse A few))

theorem raw_prefix_counts (r a : Nat)
    (secure : WithRegistration S q reveal (fun _ : Unit ↦ rawPrefixes pm pq S A (Prefixes.price pm r a)))
    (extra : RandomBits.Unary.Root S.S S.T q S.e (prefixRoot pm pq S A (Prefixes.price pm r a)))
    (yes : rawSupports hh S A (Prefixes.counts A.d r a)) :
    UniformSmall (rawKI S hh A.player q) := by
  have sparse := ((withRegistration_iff ok.bits).mp secure).2
  exact raw_prefixes pm pq room ok A (Prefixes.price pm r a) secure extra
    ((Prefixes.counts_sub pm A.d r a).raw_on pm pq room sparse A
      (small_on (raw_mass_zero hh S A yes)))

end

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
