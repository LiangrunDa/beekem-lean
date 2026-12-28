module

public import Proofs.BeeKEM.Security.SelectLevelsSpotPortion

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

variable {p : PublicEvent m} (u : Spot.Test m q) (G : Grouping m q)

section
variable (T : FlexCase P bits m q) (common : Admission.Common T.d p) (read : Spot.Reads u T.d p)
include read

theorem flex_portion
    (secure : WithRegistration S q reveal (flexSpot pq (Spot.catalog pm pq common) u S T)) :
    WindowSmall q (flexEvent hh S T (Spot.portion T.d p)) :=
  (Spot.exact_portion pm pq common read).transfer (flexScore hh S T)
    (flex_spot pm pq room ok _ u T secure)

theorem flex_portion_groups
    (secure : WithRegistration S q reveal (flexPool pq (Spot.catalog pm pq common) u G hh S T)) :
    WindowSmall q (Spot.variation T.d (Spot.portion T.d p) G (flexScore hh S T)) :=
  (Spot.exact_portion pm pq common read).variation T.d G (flexScore hh S T)
    (flex_pool pm pq room ok _ u G T secure)

end

section
variable (A : RawCase P bits m q) (common : Admission.Common A.d p) (read : Spot.Reads u A.d p)
include read

theorem raw_portion
    (secure : WithRegistration S q reveal (rawSpot pq (Spot.catalog pm pq common) u S A))
    (extra : ∀ b, RandomBits.Unary.Root S.S S.T q S.e
      (spotRoot pq (Spot.catalog pm pq common) u S A b)) :
    WindowSmall q (rawEvent hh S A (Spot.portion A.d p)) :=
  (Spot.exact_portion pm pq common read).transfer (rawScore hh S A)
    (raw_spot pm pq room ok _ u A secure extra)

theorem raw_portion_groups
    (secure : WithRegistration S q reveal (rawPool pq (Spot.catalog pm pq common) u G hh S A))
    (extra : ∀ j, RandomBits.Unary.Root S.S S.T q S.e
      (poolRoot pq (Spot.catalog pm pq common) u G hh S A j)) :
    WindowSmall q (Spot.variation A.d (Spot.portion A.d p) G (rawScore hh S A)) :=
  (Spot.exact_portion pm pq common read).variation A.d G (rawScore hh S A)
    (raw_pool pm pq room ok _ u G A secure extra)

end

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
