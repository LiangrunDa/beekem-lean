module

public import Proofs.BeeKEM.Security.SelectLevelsConePlayers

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

open History (Recurrent causal decode)

noncomputable def flexCausal (pq : PolyBound q) (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (T : FlexCase P bits m q) (b : Nat) :=
  flexLabels (causal T.d) (decode T.d) pq hh S T b

section
variable (T : FlexCase P bits m q) (seen : Recurrent (flexLaw hh S T) T.d)
    (secure : WithRegistration S q reveal (flexCausal pq hh S T))
include seen secure

theorem flex_causal_player_iff :
    UniformSmall (flexKI S hh T.player) ↔ WindowSmall q (flexEvent hh S T (overdue T.d)) := by
  obtain ⟨core,sparse⟩ := (withRegistration_iff ok.bits).mp secure
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.flex_eq,(flex_labels_close pm pq room ok _ _ T sparse
    (History.resolves T.d) seen (Checks.of_core core)).iff_small,window_iff]

theorem flex_causal_player
    (good : SmallOn bits (flexMass hh S T (exceptFor (reviewed T.d)))) :
    UniformSmall (flexKI S hh T.player) := by
  have sparse := ((withRegistration_iff ok.bits).mp secure).2
  exact (flex_causal_player_iff pm pq room ok T seen secure).mpr
    (flex_of_on T ((reviewed_sub T.d).flex_on pm pq room sparse T good))

end

section
variable (seen : ∀ T : FlexCase P bits m q, Recurrent (flexLaw hh S T) T.d)
    (secure : WithRegistration S q reveal (fun x : FlexCase P bits m q × Nat ↦
      flexCausal pq hh S x.1 x.2))
include seen secure

theorem flex_causal_test :
    Target.FlexTest hh S m q ↔ ∀ T : FlexCase P bits m q,
      WindowSmall q (flexEvent hh S T (overdue T.d)) := by
  obtain ⟨core,sparse⟩ := (withRegistration_iff ok.bits).mp secure
  refine flex_test_close (fun T ↦ flexEvent hh S T (overdue T.d)) fun T ↦ ?_
  exact flex_labels_close pm pq room ok _ _ T sparse (History.resolves T.d)
    (seen T) (fun b ↦ Checks.of_core core (T,b))

include ph small in
theorem flex_causal :
    FlexAll hh S m q ↔ ∀ T : FlexCase P bits m q,
      WindowSmall q (flexEvent hh S T (overdue T.d)) :=
  (Target.flex_all pm ok.bits pq ph room small).trans
    (flex_causal_test pm pq room ok seen secure)

end

noncomputable def rawCausal (pq : PolyBound q) (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (A : RawCase P bits m q) (b : Nat) :=
  rawLabels (causal A.d) (decode A.d) pq hh S A b

noncomputable def causalRoot (pq : PolyBound q) (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (A : RawCase P bits m q) (b : Nat) :=
  labelsRoot (causal A.d) (decode A.d) pq hh S A b

section
variable (A : RawCase P bits m q) (seen : Recurrent (rawLaw hh S A) A.d)
    (secure : WithRegistration S q reveal (rawCausal pq hh S A))
    (extra : ∀ b, RandomBits.Unary.Root S.S S.T q S.e (causalRoot pq hh S A b))
include seen secure extra

theorem raw_causal_player_iff :
    UniformSmall (rawKI S hh A.player q) ↔ WindowSmall q (rawEvent hh S A (overdue A.d)) := by
  obtain ⟨core,sparse⟩ := (withRegistration_iff ok.bits).mp secure
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.raw_eq,(raw_labels_close pm pq room ok _ _ A sparse
    (History.resolves A.d) seen (Checks.of_core core) extra).iff_small,window_iff]

theorem raw_causal_player
    (good : SmallOn bits (rawMass hh S A (exceptFor (reviewed A.d)))) :
    UniformSmall (rawKI S hh A.player q) := by
  have sparse := ((withRegistration_iff ok.bits).mp secure).2
  exact (raw_causal_player_iff pm pq room ok A seen secure extra).mpr
    (raw_of_on A ((reviewed_sub A.d).raw_on pm pq room sparse A good))

end

section
variable (seen : ∀ A : RawCase P bits m q, Recurrent (rawLaw hh S A) A.d)
    (secure : WithRegistration S q reveal (fun x : RawCase P bits m q × Nat ↦
      rawCausal pq hh S x.1 x.2))
    (extra : ∀ (A : RawCase P bits m q) (b : Nat), RandomBits.Unary.Root S.S S.T q S.e (causalRoot pq hh S A b))
include seen secure extra

theorem raw_causal_test :
    Target.RawTest hh S m q ↔ ∀ A : RawCase P bits m q,
      WindowSmall q (rawEvent hh S A (overdue A.d)) := by
  obtain ⟨core,sparse⟩ := (withRegistration_iff ok.bits).mp secure
  refine raw_test_close (fun A ↦ rawEvent hh S A (overdue A.d)) fun A ↦ ?_
  exact raw_labels_close pm pq room ok _ _ A sparse (History.resolves A.d)
    (seen A) (fun b ↦ Checks.of_core core (A,b)) (extra A)

include ph small in
theorem raw_causal :
    RawAll hh S m q ↔ ∀ A : RawCase P bits m q,
      WindowSmall q (rawEvent hh S A (overdue A.d)) :=
  (Target.raw_all pm ok.bits pq ph room small).trans
    (raw_causal_test pm pq room ok seen secure extra)

end

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
