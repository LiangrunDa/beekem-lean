module

public import Proofs.BeeKEM.Security.SelectLevelsFoldCounts

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Folded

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

namespace Threshold

open Varying (height poly_height)
open Registration
open Cuts (Full price)

variable (pm : PolyBound m) (pq : PolyBound q)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

variable (r a : Nat)
include room ok

section
variable (T : FlexCase P bits m q)
    (secure : WithRegistration S q reveal
      (fun _ : Unit ↦ flex pm pq (poly pq r a) (Spot.always m q) S T))
include secure

theorem flex_counts (all : flexSupports hh S T (counts T.d r a)) :
    UniformSmall (flexKI S hh T.player) :=
  flex_supported pm pq (poly pq r a) room ok T secure (counts_sub T.d r a) all

theorem flex_current (all : flexSupports hh S T (current T.d r a)) :
    UniformSmall (flexKI S hh T.player) :=
  flex_supported pm pq (poly pq r a) room ok T secure (current_sub T.d r a) all

end

section
variable (A : RawCase P bits m q)
    (secure : WithRegistration S q reveal
      (fun _ : Unit ↦ raw pm pq (poly pq r a) (Spot.always m q) S A))
    (out : RandomBits.Unary.Root S.S S.T q S.e (root pm pq (poly pq r a) (Spot.always m q) S A))
include secure out

theorem raw_counts (all : rawSupports hh S A (counts A.d r a)) :
    UniformSmall (rawKI S hh A.player q) :=
  raw_supported pm pq (poly pq r a) room ok A secure out (counts_sub A.d r a) all

theorem raw_current (all : rawSupports hh S A (current A.d r a)) :
    UniformSmall (rawKI S hh A.player q) :=
  raw_supported pm pq (poly pq r a) room ok A secure out (current_sub A.d r a) all

end

end Threshold

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Folded
