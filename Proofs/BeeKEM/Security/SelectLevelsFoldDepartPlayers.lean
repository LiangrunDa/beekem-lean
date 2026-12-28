module

public import Proofs.BeeKEM.Security.SelectLevelsFoldDepartEvents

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

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q) (pl : PolyBound L)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

open Subview (quota)

variable (w n : Nat)
include room ok

section
variable (T : FlexCase P bits m q)

theorem flex_scope (secure : WithRegistration S q reveal
    (fun _ : Unit ↦ flex pm pq pl (Spot.always m q) S T))
    (all : flexSupports hh S T (scopeOK T.d L)) :
    UniformSmall (flexKI S hh T.player) :=
  flex_supported pm pq pl room ok T secure (scope_safe T.d L) all

theorem flex_departures (secure : WithRegistration S q reveal
    (fun _ : Unit ↦ flex pm pq (seats_poly pq (quota w n)) (Spot.always m q) S T))
    (all : flexSupports hh S T (boundedDepartures T.d w n)) :
    UniformSmall (flexKI S hh T.player) ↔ WindowSmall q (flexEvent hh S T (overdue T.d)) :=
  flex_between pm pq (seats_poly pq (quota w n)) room ok T secure
    (between_departures T.d w n) (small_on (flex_mass_zero hh S T all))

theorem flex_clear_departures (secure : WithRegistration S q reveal
    (fun _ : Unit ↦ flex pm pq (seats_poly pq (quota w n)) (Spot.always m q) S T))
    (all : flexSupports hh S T (clearDepartures T.d w n)) :
    UniformSmall (flexKI S hh T.player) :=
  flex_supported pm pq (seats_poly pq (quota w n)) room ok T secure
    (departures_safe T.d w n) all

end

section
variable (A : RawCase P bits m q)

theorem raw_scope (secure : WithRegistration S q reveal
    (fun _ : Unit ↦ raw pm pq pl (Spot.always m q) S A))
    (out : RandomBits.Unary.Root S.S S.T q S.e
      (root pm pq pl (Spot.always m q) S A))
    (all : rawSupports hh S A (scopeOK A.d L)) :
    UniformSmall (rawKI S hh A.player q) :=
  raw_supported pm pq pl room ok A secure out (scope_safe A.d L) all

theorem raw_departures (secure : WithRegistration S q reveal
    (fun _ : Unit ↦ raw pm pq (seats_poly pq (quota w n)) (Spot.always m q) S A))
    (out : RandomBits.Unary.Root S.S S.T q S.e
      (root pm pq (seats_poly pq (quota w n)) (Spot.always m q) S A))
    (all : rawSupports hh S A (boundedDepartures A.d w n)) :
    UniformSmall (rawKI S hh A.player q) ↔ WindowSmall q (rawEvent hh S A (overdue A.d)) :=
  raw_between pm pq (seats_poly pq (quota w n)) room ok A secure out
    (between_departures A.d w n) (small_on (raw_mass_zero hh S A all))

theorem raw_clear_departures (secure : WithRegistration S q reveal
    (fun _ : Unit ↦ raw pm pq (seats_poly pq (quota w n)) (Spot.always m q) S A))
    (out : RandomBits.Unary.Root S.S S.T q S.e
      (root pm pq (seats_poly pq (quota w n)) (Spot.always m q) S A))
    (all : rawSupports hh S A (clearDepartures A.d w n)) :
    UniformSmall (rawKI S hh A.player q) :=
  raw_supported pm pq (seats_poly pq (quota w n)) room ok A secure out
    (departures_safe A.d w n) all

end

end Threshold

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Folded
