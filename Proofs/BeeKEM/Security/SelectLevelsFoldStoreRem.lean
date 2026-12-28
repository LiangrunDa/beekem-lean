module

public import Proofs.BeeKEM.Security.SelectLevelsFoldStoreCrowd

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

def Remainder (d : Target.Selectors m q) (r : PublicEvent m) : Prop :=
  ∃ D : Library m q, ActualEq (D.missed d) r

theorem names_rem (pm : PolyBound m) (pq : PolyBound q) (R : Nat) (d : Target.Selectors m q) :
    Remainder d (crowded R d) := ⟨names pm pq R,names_missed pm pq R d⟩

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
include one

theorem flex_remainder (T : FlexCase P bits m q) {e : PublicEvent m} (miss : Remainder T.d e) :
    UniformSmall (flexKI S hh T.player) ↔ WindowSmall q (flexEvent hh S T e) := by
  obtain ⟨D,eq⟩ := miss
  rw [D.flex_iff pm pq room one T,eq.flex T]

theorem flex_remainders {e : Target.Selectors m q → PublicEvent m}
    (miss : ∀ d, Remainder d (e d)) :
    Target.FlexTest hh S m q ↔
      ∀ T : FlexCase P bits m q, WindowSmall q (flexEvent hh S T (e T.d)) := by
  constructor
  · intro all T
    exact (flex_remainder pm pq room one T (miss T.d)).mp (all _ _ T.fast T.before)
  intro all d σ player fast before
  let c : FlexCase P bits m q := ⟨σ,d,player,fast,before⟩
  exact (flex_remainder pm pq room one c (miss c.d)).mpr (all c)

theorem flex_crowded (R : Nat) :
    Target.FlexTest hh S m q ↔
      ∀ T : FlexCase P bits m q, WindowSmall q (flexEvent hh S T (crowded R T.d)) :=
  flex_remainders pm pq room one (names_rem pm pq R)

end

section
variable (one : Immediate.RawCheck S m (expanded m q))
include one

theorem raw_remainder (A : RawCase P bits m q) {e : PublicEvent m} (miss : Remainder A.d e) :
    UniformSmall (rawKI S hh A.player q) ↔ WindowSmall q (rawEvent hh S A e) := by
  obtain ⟨D,eq⟩ := miss
  rw [D.raw_iff pm pq room one A,eq.raw A]

theorem raw_remainders {e : Target.Selectors m q → PublicEvent m}
    (miss : ∀ d, Remainder d (e d)) :
    Target.RawTest hh S m q ↔
      ∀ A : RawCase P bits m q, WindowSmall q (rawEvent hh S A (e A.d)) := by
  constructor
  · intro all A
    exact (raw_remainder pm pq room one A (miss A.d)).mp (all _ _ A.fast A.before)
  intro all d σ player fast before
  let c : RawCase P bits m q := ⟨σ,d,player,fast,before⟩
  exact (raw_remainder pm pq room one c (miss c.d)).mpr (all c)

theorem raw_crowded (R : Nat) :
    Target.RawTest hh S m q ↔
      ∀ A : RawCase P bits m q, WindowSmall q (rawEvent hh S A (crowded R A.d)) :=
  raw_remainders pm pq room one (names_rem pm pq R)

end

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
