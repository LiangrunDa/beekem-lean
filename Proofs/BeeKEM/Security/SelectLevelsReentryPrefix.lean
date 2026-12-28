module

public import Proofs.BeeKEM.Security.SelectLevelsReentryLimits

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

theorem flex_row_bounds (J : Limits)
    (secure : WithRegistration S q reveal (fun _ : Unit ↦ flexPrefixes pm pq S T J))
    (yes : flexSupports hh S T (Prefixes.rowBounds T.d J)) :
    UniformSmall (flexKI S hh T.player) := by
  have sparse := ((withRegistration_iff ok.bits).mp secure).2
  exact flex_prefixes pm pq room ok T J secure
    ((Prefixes.row_bounds_sub T.d J).flex_on pm pq room sparse T
      (small_on (flex_mass_zero hh S T yes)))

theorem flex_ordered_bounds (J : Limits)
    (secure : WithRegistration S q reveal (fun _ : Unit ↦ flexPrefixes pm pq S T J))
    (yes : flexSupports hh S T (Prefixes.orderedBounds T.d J)) :
    UniformSmall (flexKI S hh T.player) := by
  have sparse := ((withRegistration_iff ok.bits).mp secure).2
  exact flex_prefixes pm pq room ok T J secure
    ((Prefixes.ordered_bounds_sub T.d J).flex_on pm pq room sparse T
      (small_on (flex_mass_zero hh S T yes)))

theorem flex_split_counts (r a b : Nat)
    (secure : WithRegistration S q reveal (fun _ : Unit ↦ flexPrefixes pm pq S T (Prefixes.splitPrice pm r a b)))
    (yes : flexSupports hh S T (Prefixes.splitCounts T.d r a b)) :
    UniformSmall (flexKI S hh T.player) := by
  have sparse := ((withRegistration_iff ok.bits).mp secure).2
  exact flex_prefixes pm pq room ok T (Prefixes.splitPrice pm r a b) secure
    ((Prefixes.split_counts_sub T.d pm r a b).flex_on pm pq room sparse T
      (small_on (flex_mass_zero hh S T yes)))

end

section
variable (A : RawCase P bits m q)

theorem raw_row_bounds (J : Limits)
    (secure : WithRegistration S q reveal (fun _ : Unit ↦ rawPrefixes pm pq S A J))
    (extra : RandomBits.Unary.Root S.S S.T q S.e (prefixRoot pm pq S A J))
    (yes : rawSupports hh S A (Prefixes.rowBounds A.d J)) :
    UniformSmall (rawKI S hh A.player q) := by
  have sparse := ((withRegistration_iff ok.bits).mp secure).2
  exact raw_prefixes pm pq room ok A J secure extra
    ((Prefixes.row_bounds_sub A.d J).raw_on pm pq room sparse A
      (small_on (raw_mass_zero hh S A yes)))

theorem raw_ordered_bounds (J : Limits)
    (secure : WithRegistration S q reveal (fun _ : Unit ↦ rawPrefixes pm pq S A J))
    (extra : RandomBits.Unary.Root S.S S.T q S.e (prefixRoot pm pq S A J))
    (yes : rawSupports hh S A (Prefixes.orderedBounds A.d J)) :
    UniformSmall (rawKI S hh A.player q) := by
  have sparse := ((withRegistration_iff ok.bits).mp secure).2
  exact raw_prefixes pm pq room ok A J secure extra
    ((Prefixes.ordered_bounds_sub A.d J).raw_on pm pq room sparse A
      (small_on (raw_mass_zero hh S A yes)))

theorem raw_split_counts (r a b : Nat)
    (secure : WithRegistration S q reveal (fun _ : Unit ↦ rawPrefixes pm pq S A (Prefixes.splitPrice pm r a b)))
    (extra : RandomBits.Unary.Root S.S S.T q S.e (prefixRoot pm pq S A (Prefixes.splitPrice pm r a b)))
    (yes : rawSupports hh S A (Prefixes.splitCounts A.d r a b)) :
    UniformSmall (rawKI S hh A.player q) := by
  have sparse := ((withRegistration_iff ok.bits).mp secure).2
  exact raw_prefixes pm pq room ok A (Prefixes.splitPrice pm r a b) secure extra
    ((Prefixes.split_counts_sub A.d pm r a b).raw_on pm pq room sparse A
      (small_on (raw_mass_zero hh S A yes)))

end

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
