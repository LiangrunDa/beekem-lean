module

public import Proofs.BeeKEM.Security.SelectLevelsTurnsEvents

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

open TurnEvents (rejected)

section
variable (T : FlexCase P bits m q)

theorem flex_turn_iff (J : Prefixes.Limits)
    (secure : WithRegistration S q reveal (fun _ : Unit ↦ flexPrefixes pm pq S T J))
    (few : SmallOn bits (flexMass hh S T (exceptFor (Prefixes.paid T.d J)))) :
    UniformSmall (flexKI S hh T.player) ↔ WindowSmall q (flexEvent hh S T (rejected T.d)) := by
  have sparse := ((withRegistration_iff ok.bits).mp secure).2
  have close := (TurnEvents.same T.d).flex_active (hh := hh) pm pq room sparse T
  exact (flex_prefix_iff pm pq room ok T J secure few).trans
    ((window_iff _ _).symm.trans (close.iff_small.trans (window_iff _ _)))

theorem flex_turn_counts (r a : Nat)
    (secure : WithRegistration S q reveal (fun _ : Unit ↦ flexPrefixes pm pq S T (Prefixes.price pm r a)))
    (yes : flexSupports hh S T (TurnEvents.counts T.d r a)) :
    UniformSmall (flexKI S hh T.player) := by
  have sparse := ((withRegistration_iff ok.bits).mp secure).2
  exact flex_prefixes pm pq room ok T (Prefixes.price pm r a) secure
    ((TurnEvents.safe_sub pm T.d r a).flex_on pm pq room sparse T
      (small_on (flex_mass_zero hh S T yes)))

theorem flex_turn_shielded (r a : Nat)
    (secure : WithRegistration S q reveal (fun _ : Unit ↦ flexPrefixes pm pq S T (Prefixes.price pm r a)))
    (yes : flexSupports hh S T (TurnEvents.shielded T.d r a)) :
    UniformSmall (flexKI S hh T.player) := by
  have sparse := ((withRegistration_iff ok.bits).mp secure).2
  exact flex_prefixes pm pq room ok T (Prefixes.price pm r a) secure
    ((TurnEvents.shield_sub pm T.d r a).flex_on pm pq room sparse T
      (small_on (flex_mass_zero hh S T yes)))

end

section
variable (A : RawCase P bits m q)

theorem raw_turn_iff (J : Prefixes.Limits)
    (secure : WithRegistration S q reveal (fun _ : Unit ↦ rawPrefixes pm pq S A J))
    (extra : RandomBits.Unary.Root S.S S.T q S.e (prefixRoot pm pq S A J))
    (few : SmallOn bits (rawMass hh S A (exceptFor (Prefixes.paid A.d J)))) :
    UniformSmall (rawKI S hh A.player q) ↔ WindowSmall q (rawEvent hh S A (rejected A.d)) := by
  have sparse := ((withRegistration_iff ok.bits).mp secure).2
  have close := (TurnEvents.same A.d).raw_active (hh := hh) pm pq room sparse A
  exact (raw_prefix_iff pm pq room ok A J secure extra few).trans
    ((window_iff _ _).symm.trans (close.iff_small.trans (window_iff _ _)))

theorem raw_turn_counts (r a : Nat)
    (secure : WithRegistration S q reveal (fun _ : Unit ↦ rawPrefixes pm pq S A (Prefixes.price pm r a)))
    (extra : RandomBits.Unary.Root S.S S.T q S.e (prefixRoot pm pq S A (Prefixes.price pm r a)))
    (yes : rawSupports hh S A (TurnEvents.counts A.d r a)) :
    UniformSmall (rawKI S hh A.player q) := by
  have sparse := ((withRegistration_iff ok.bits).mp secure).2
  exact raw_prefixes pm pq room ok A (Prefixes.price pm r a) secure extra
    ((TurnEvents.safe_sub pm A.d r a).raw_on pm pq room sparse A
      (small_on (raw_mass_zero hh S A yes)))

theorem raw_turn_shielded (r a : Nat)
    (secure : WithRegistration S q reveal (fun _ : Unit ↦ rawPrefixes pm pq S A (Prefixes.price pm r a)))
    (extra : RandomBits.Unary.Root S.S S.T q S.e (prefixRoot pm pq S A (Prefixes.price pm r a)))
    (yes : rawSupports hh S A (TurnEvents.shielded A.d r a)) :
    UniformSmall (rawKI S hh A.player q) := by
  have sparse := ((withRegistration_iff ok.bits).mp secure).2
  exact raw_prefixes pm pq room ok A (Prefixes.price pm r a) secure extra
    ((TurnEvents.shield_sub pm A.d r a).raw_on pm pq room sparse A
      (small_on (raw_mass_zero hh S A yes)))

end

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
