module

public import Proofs.BeeKEM.Security.SelectLevelsFocusRegional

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

variable (u : Spot.Test m q) (G : Grouping m q) {p : PublicEvent m}

section
noncomputable def flexFocus (pq : PolyBound q) (u : Spot.Test m q) (G : Grouping m q)
    (hh : ∀ z, 0 < h z) (S : Setup P bits) (T : FlexCase P bits m q) (j : Nat × Bool × Bool) :=
  flexPool pq (Attention.sweep (flexLaw hh S T) T.d j.1) u G hh S T j.2

variable (T : FlexCase P bits m q) (read : Spot.Reads u T.d p)
    (secure : WithRegistration S q reveal (flexFocus pq u G hh S T))
include read secure

theorem flex_tracks : Spot.Tracks (flexLaw hh S T) T.d p G (flexScore hh S T) := by
  obtain ⟨core,sparse⟩ := (withRegistration_iff ok.bits).mp secure
  refine Spot.tracks read (flex_additive hh S T) fun b ↦ ?_
  exact flex_pool_small pm pq room ok (Attention.sweep (flexLaw hh S T) T.d b)
    u G T sparse (fun j ↦ Checks.of_core core (b,j))

theorem flex_tracks_isolated :
    ∃ r, (∀ z k t, r z k t → Spot.portion T.d p z k t) ∧
      Attention.Isolated bits T.d (flexMass hh S T) r ∧
      Spot.Agrees T.d (Spot.portion T.d p) r G (flexScore hh S T) := by
  obtain ⟨r,sub,yes,close⟩ :=
    (flex_tracks pm pq room ok u G T read secure).exists_tail
  exact ⟨r,sub,((flex_compares hh S T).isolated pm pq).mp yes,close⟩

theorem flex_regional (yes : Attention.Regional bits T.d (flexMass hh S T) p) :
    WindowSmall q (Spot.variation T.d (Spot.portion T.d p) G (flexScore hh S T)) :=
  (flex_tracks pm pq room ok u G T read secure).small
    (flex_dominated hh S T) (((flex_compares hh S T).regional pm pq).mpr yes)

theorem flex_tracks_iff :
    WindowSmall q (Spot.variation T.d (Spot.portion T.d p) G (flexScore hh S T)) ↔
      Attention.OftenSmall q (fun R ↦ Spot.variation T.d
        (Spot.tail (flexLaw hh S T) T.d p R) G (flexScore hh S T)) :=
  (flex_tracks pm pq room ok u G T read secure).iff_slow

end

section
noncomputable def rawFocus (pq : PolyBound q) (u : Spot.Test m q) (G : Grouping m q)
    (hh : ∀ z, 0 < h z) (S : Setup P bits) (A : RawCase P bits m q) (j : Nat × Bool × Bool) :=
  rawPool pq (Attention.sweep (rawLaw hh S A) A.d j.1) u G hh S A j.2

noncomputable def focusRoot (pq : PolyBound q) (u : Spot.Test m q) (G : Grouping m q)
    (hh : ∀ z, 0 < h z) (S : Setup P bits) (A : RawCase P bits m q) (j : Nat × Bool × Bool) :=
  poolRoot pq (Attention.sweep (rawLaw hh S A) A.d j.1) u G hh S A j.2

variable (A : RawCase P bits m q) (read : Spot.Reads u A.d p)
    (secure : WithRegistration S q reveal (rawFocus pq u G hh S A))
    (extra : ∀ j, RandomBits.Unary.Root S.S S.T q S.e (focusRoot pq u G hh S A j))
include read secure extra

theorem raw_tracks : Spot.Tracks (rawLaw hh S A) A.d p G (rawScore hh S A) := by
  obtain ⟨core,sparse⟩ := (withRegistration_iff ok.bits).mp secure
  refine Spot.tracks read (raw_additive hh S A) fun b ↦ ?_
  exact raw_pool_small pm pq room ok (Attention.sweep (rawLaw hh S A) A.d b)
    u G A sparse (fun j ↦ Checks.of_core core (b,j)) (fun j ↦ extra (b,j))

theorem raw_tracks_isolated :
    ∃ r, (∀ z k t, r z k t → Spot.portion A.d p z k t) ∧
      Attention.Isolated bits A.d (rawMass hh S A) r ∧
      Spot.Agrees A.d (Spot.portion A.d p) r G (rawScore hh S A) := by
  obtain ⟨r,sub,yes,close⟩ :=
    (raw_tracks pm pq room ok u G A read secure extra).exists_tail
  exact ⟨r,sub,((raw_compares hh S A).isolated pm pq).mp yes,close⟩

theorem raw_regional (yes : Attention.Regional bits A.d (rawMass hh S A) p) :
    WindowSmall q (Spot.variation A.d (Spot.portion A.d p) G (rawScore hh S A)) :=
  (raw_tracks pm pq room ok u G A read secure extra).small
    (raw_dominated hh S A) (((raw_compares hh S A).regional pm pq).mpr yes)

theorem raw_tracks_iff :
    WindowSmall q (Spot.variation A.d (Spot.portion A.d p) G (rawScore hh S A)) ↔
      Attention.OftenSmall q (fun R ↦ Spot.variation A.d
        (Spot.tail (rawLaw hh S A) A.d p R) G (rawScore hh S A)) :=
  (raw_tracks pm pq room ok u G A read secure extra).iff_slow

end

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
