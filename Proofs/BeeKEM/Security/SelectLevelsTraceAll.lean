module

public import Proofs.BeeKEM.Security.SelectLevelsTraceFamily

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

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z)
    (ok : S.Fast) (small : Negligible S.honestError)
    (sparse : Sparse S)

include pm pq room ok sparse

section
variable {C : FlexCase P bits m q → TraceBudget q}
    (secure : Paper.Menu.Core S q reveal (fun T ↦ flexRanked ((C T).guide m) S T))
include secure

theorem flex_trace_test :
    Target.FlexTest hh S m q ↔ ∀ T : FlexCase P bits m q,
      WindowSmall q (flexEvent hh S T ((C T).missing T.d)) :=
  flex_test_close (fun T ↦ flexEvent hh S T ((C T).missing T.d)) fun T ↦
    (C T).flex_close T pm pq room sparse ok (Checks.of_core secure T)

include ph small in
theorem flex_trace :
    FlexAll hh S m q ↔ ∀ T : FlexCase P bits m q,
      WindowSmall q (flexEvent hh S T ((C T).missing T.d)) :=
  (Target.flex_all pm ok.bits pq ph room small).trans
    (flex_trace_test pm pq room ok sparse secure)

end

section
variable {R : Nat → Nat} (D : Budgeted q R) (T : FlexCase P bits m q)
    (tests : Checks S q (flexRanked (D.guide m) S T))
include tests

theorem Budgeted.flex_overdue (few : UniformSmall (flexCrowded S T R)) :
    UniformSmall (flexKI S hh T.player) ↔ WindowSmall q (flexEvent hh S T (overdue T.d)) := by
  rw [D.flex_capacity pm pq room ok sparse T tests few,← window_iff,← window_iff]
  exact (flex_overdue_close T pm pq room sparse).iff_small

end

section
variable {C : RawCase P bits m q → TraceBudget q}
    (secure : Paper.Menu.Core S q reveal (fun A ↦ rawRanked ((C A).guide m) S A))
    (extra : ∀ A, RandomBits.Unary.Root S.S S.T q S.e (rankedRoot ((C A).guide m) S A))
include secure extra

theorem raw_trace_test :
    Target.RawTest hh S m q ↔ ∀ A : RawCase P bits m q,
      WindowSmall q (rawEvent hh S A ((C A).missing A.d)) :=
  raw_test_close (fun A ↦ rawEvent hh S A ((C A).missing A.d)) fun A ↦
    (C A).raw_close A pm pq room sparse ok (Checks.of_core secure A) (extra A)

include ph small in
theorem raw_trace :
    RawAll hh S m q ↔ ∀ A : RawCase P bits m q,
      WindowSmall q (rawEvent hh S A ((C A).missing A.d)) :=
  (Target.raw_all pm ok.bits pq ph room small).trans
    (raw_trace_test pm pq room ok sparse secure extra)

end

section
variable {R : Nat → Nat} (D : Budgeted q R) (A : RawCase P bits m q)
    (tests : Checks S q (rawRanked (D.guide m) S A))
    (extra : RandomBits.Unary.Root S.S S.T q S.e (rankedRoot (D.guide m) S A))
include tests extra

theorem Budgeted.raw_overdue (few : UniformSmall (rawCrowded S A R)) :
    UniformSmall (rawKI S hh A.player q) ↔ WindowSmall q (rawEvent hh S A (overdue A.d)) := by
  rw [D.raw_capacity pm pq room ok sparse A tests extra few,← window_iff,← window_iff]
  exact (raw_overdue_close A pm pq room sparse).iff_small

end

omit pq
variable (few : Cover.Logarithmic (Cover.need q))

section
variable (secure : Paper.Menu.Core S q reveal (fun T : FlexCase P bits m q ↦
      flexRanked ((Budgeted.atNeed few).guide m) S T))
include few secure

theorem flex_log_trace_test :
    Target.FlexTest hh S m q ↔ ∀ T : FlexCase P bits m q,
      WindowSmall q (flexEvent hh S T (overdue T.d)) := by
  rw [flex_log_denied_test pm room ok sparse few secure]
  refine forall_congr' fun T ↦ ?_
  rw [← window_iff,← window_iff]
  exact (flex_overdue_close T pm (query_poly few) room sparse).iff_small

include ph small in
theorem flex_log_trace :
    FlexAll hh S m q ↔ ∀ T : FlexCase P bits m q,
      WindowSmall q (flexEvent hh S T (overdue T.d)) :=
  (Target.flex_all pm ok.bits (query_poly few) ph room small).trans
    (flex_log_trace_test pm room ok sparse few secure)

end

section
variable (secure : Paper.Menu.Core S q reveal (fun A : RawCase P bits m q ↦
      rawRanked ((Budgeted.atNeed few).guide m) S A))
    (extra : ∀ A : RawCase P bits m q, RandomBits.Unary.Root S.S S.T q S.e
      (rankedRoot ((Budgeted.atNeed few).guide m) S A))
include few secure extra

theorem raw_log_trace_test :
    Target.RawTest hh S m q ↔ ∀ A : RawCase P bits m q,
      WindowSmall q (rawEvent hh S A (overdue A.d)) := by
  rw [raw_log_denied_test pm room ok sparse few secure extra]
  refine forall_congr' fun A ↦ ?_
  rw [← window_iff,← window_iff]
  exact (raw_overdue_close A pm (query_poly few) room sparse).iff_small

include ph small in
theorem raw_log_trace :
    RawAll hh S m q ↔ ∀ A : RawCase P bits m q,
      WindowSmall q (rawEvent hh S A (overdue A.d)) :=
  (Target.raw_all pm ok.bits (query_poly few) ph room small).trans
    (raw_log_trace_test pm room ok sparse few secure extra)

end

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
