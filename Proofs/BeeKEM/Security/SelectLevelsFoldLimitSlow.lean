module

public import Proofs.BeeKEM.Security.SelectLevelsFoldLimitRare

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (Program Programs clipped clipped_le clipped_pos)
open Levels.Online
open Phase.Learning.Meter (Generator)

open Varying (height poly_height)
open Registration
open Phase.Private.Binary.Universal (freeze freeze_raw freeze_flex)
open Phase.Private.Window.Sampler.Bucket (half)
open Family.Policies

variable {r : Nat → Nat}

open Pinned (Schedule)
open Pinned.Ancestry (Tokens)
open Spot (component variation Score Additive)
open FinalTests (event)

open Forecast (expanded longer upper)
open Storage (Screens)
open Agreement

namespace Limit

open Attention (Law mass mass_mono Compares SlowClose SlowSmall OftenSmall Slowly)
open Concentration (Weights miss)

variable {W : Law m} {d : Target.Selectors m q} {e : PublicEvent m}
    {R : Nat → Nat} {a b z k : Nat}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

include pm pq room

section
variable (one : Immediate.FlexCheck S m (expanded m q))
    (T : FlexCase P bits m q)
include one

theorem flex_stage (b : Nat) :
    Residual.Close (totalFlex hh S T.player)
      (fun z k ↦ flexEvent hh S T (stage (flexLaw hh S T) T.d pq b) z (clipped q z k)) := by
  obtain ⟨D,same⟩ := implement (flexLaw hh S T) T.d pm pq b
  rw [← same.flex T]
  exact D.flex_close pm pq room one T

theorem flex_slow : SlowClose q (totalFlex hh S T.player)
    (fun R ↦ flexEvent hh S T (tail (flexLaw hh S T) T.d pq R)) :=
  Attention.slowClose (fun b ↦ flex_stage pm pq room one T b) (fun _ _ _ ↦ rfl)

theorem flex_select : ∃ R, Growing R ∧ Rare (flexLaw hh S T) T.d R (tail (flexLaw hh S T) T.d pq R) ∧
    Residual.Close (totalFlex hh S T.player)
      (fun z k ↦ flexEvent hh S T (tail (flexLaw hh S T) T.d pq R) z (clipped q z k)) := by
  obtain ⟨R,grow,close⟩ := (flex_slow (hh := hh) pm pq room one T).some
  exact ⟨R,grow,tail_rare _ _ _ _,close⟩

theorem flex_iff :
    UniformSmall (flexKI S hh T.player) ↔ OftenSmall q
      (fun R ↦ flexEvent hh S T (tail (flexLaw hh S T) T.d pq R)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.flex_eq]
  exact (flex_slow pm pq room one T).iff_often

theorem flex_test :
    Target.FlexTest hh S m q ↔
      ∀ T : FlexCase P bits m q, OftenSmall q
        (fun R ↦ flexEvent hh S T (tail (flexLaw hh S T) T.d pq R)) := by
  constructor
  · intro all c
    exact (flex_iff pm pq room one c).mp (all _ _ c.fast c.before)
  intro all d σ player fast before
  let c : FlexCase P bits m q := ⟨σ,d,player,fast,before⟩
  exact (flex_iff pm pq room one c).mpr (all c)

end

section
variable (one : Immediate.RawCheck S m (expanded m q))
    (A : RawCase P bits m q)
include one

theorem raw_stage (b : Nat) :
    Residual.Close (totalRaw m q h hh S A.player)
      (fun z k ↦ rawEvent hh S A (stage (rawLaw hh S A) A.d pq b) z (clipped q z k)) := by
  obtain ⟨D,same⟩ := implement (rawLaw hh S A) A.d pm pq b
  rw [← same.raw A]
  exact D.raw_close pm pq room one A

theorem raw_slow : SlowClose q (totalRaw m q h hh S A.player)
    (fun R ↦ rawEvent hh S A (tail (rawLaw hh S A) A.d pq R)) :=
  Attention.slowClose (fun b ↦ raw_stage pm pq room one A b) (fun _ _ _ ↦ rfl)

theorem raw_select : ∃ R, Growing R ∧ Rare (rawLaw hh S A) A.d R (tail (rawLaw hh S A) A.d pq R) ∧
    Residual.Close (totalRaw m q h hh S A.player)
      (fun z k ↦ rawEvent hh S A (tail (rawLaw hh S A) A.d pq R) z (clipped q z k)) := by
  obtain ⟨R,grow,close⟩ := (raw_slow (hh := hh) pm pq room one A).some
  exact ⟨R,grow,tail_rare _ _ _ _,close⟩

theorem raw_iff :
    UniformSmall (rawKI S hh A.player q) ↔ OftenSmall q
      (fun R ↦ rawEvent hh S A (tail (rawLaw hh S A) A.d pq R)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.raw_eq]
  exact (raw_slow pm pq room one A).iff_often

theorem raw_test :
    Target.RawTest hh S m q ↔
      ∀ A : RawCase P bits m q, OftenSmall q
        (fun R ↦ rawEvent hh S A (tail (rawLaw hh S A) A.d pq R)) := by
  constructor
  · intro all c
    exact (raw_iff pm pq room one c).mp (all _ _ c.fast c.before)
  intro all d σ player fast before
  let c : RawCase P bits m q := ⟨σ,d,player,fast,before⟩
  exact (raw_iff pm pq room one c).mpr (all c)

end

end Limit

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
