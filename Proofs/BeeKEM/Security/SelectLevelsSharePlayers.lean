module

public import Proofs.BeeKEM.Security.SelectLevelsShareTotal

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

noncomputable def flexOwnerTests (pm : PolyBound m) (pq : PolyBound q) (u : Spot.Test m q)
    (G : Grouping m q) (hh : ∀ z, 0 < h z) (S : Setup P bits) (T : FlexCase P bits m q)
    (j : Nat × Bool × Bool) :=
  flexPool pq (Share.directory (flexLaw hh S T) T.d j.1) (Share.inspect (flexLaw hh S T) T.d j.1 u)
    (Share.groups pm pq (flexLaw hh S T) T.d G j.1) hh S T j.2

variable (T : FlexCase P bits m q) (read : Spot.Reads u T.d p)
include read

theorem flex_controlled (sparse : ActiveSparse S)
    (tests : ∀ j, Checks S q (flexOwnerTests pm pq u G hh S T j)) :
    Share.Controlled (flexLaw hh S T) T.d p G (flexScore hh S T) := by
  refine Share.controlled pm pq read (flex_additive hh S T) fun b ↦ ?_
  exact flex_pool_small pm pq room ok _ _ _ T sparse
    (fun j ↦ tests (b,j))

theorem flex_share (secure : WithRegistration S q reveal (flexOwnerTests pm pq u G hh S T))
    (paired : Share.Paired (flexLaw hh S T) T.d p) :
    WindowSmall q (Share.total (flexLaw hh S T) T.d (Spot.portion T.d p) G (flexScore hh S T)) := by
  obtain ⟨core,sparse⟩ := (withRegistration_iff ok.bits).mp secure
  exact (flex_controlled pm pq room ok u G T read sparse (Checks.of_core core)).full
    (flex_dominated hh S T) paired

theorem flex_share_cut (secure : WithRegistration S q reveal (flexOwnerTests pm pq u G hh S T)) :
    ∃ R, Growing R ∧ UniformSmall (Share.agreement (flexLaw hh S T) T.d (Share.rest (flexLaw hh S T) T.d p R)) ∧
      WindowSmall q (Share.total (flexLaw hh S T) T.d (Share.taken (flexLaw hh S T) T.d p R) G (flexScore hh S T)) := by
  obtain ⟨core,sparse⟩ := (withRegistration_iff ok.bits).mp secure
  exact (flex_controlled pm pq room ok u G T read sparse (Checks.of_core core)).cut

end

section

noncomputable def rawOwnerTests (pm : PolyBound m) (pq : PolyBound q) (u : Spot.Test m q)
    (G : Grouping m q) (hh : ∀ z, 0 < h z) (S : Setup P bits) (A : RawCase P bits m q)
    (j : Nat × Bool × Bool) :=
  rawPool pq (Share.directory (rawLaw hh S A) A.d j.1) (Share.inspect (rawLaw hh S A) A.d j.1 u)
    (Share.groups pm pq (rawLaw hh S A) A.d G j.1) hh S A j.2

noncomputable def ownerRoot (pm : PolyBound m) (pq : PolyBound q) (u : Spot.Test m q)
    (G : Grouping m q) (hh : ∀ z, 0 < h z) (S : Setup P bits) (A : RawCase P bits m q)
    (j : Nat × Bool × Bool) :=
  poolRoot pq (Share.directory (rawLaw hh S A) A.d j.1) (Share.inspect (rawLaw hh S A) A.d j.1 u)
    (Share.groups pm pq (rawLaw hh S A) A.d G j.1) hh S A j.2

variable (A : RawCase P bits m q) (read : Spot.Reads u A.d p)
include read

theorem raw_controlled (sparse : ActiveSparse S)
    (tests : ∀ j, Checks S q (rawOwnerTests pm pq u G hh S A j))
    (extra : ∀ j, RandomBits.Unary.Root S.S S.T q S.e (ownerRoot pm pq u G hh S A j)) :
    Share.Controlled (rawLaw hh S A) A.d p G (rawScore hh S A) := by
  refine Share.controlled pm pq read (raw_additive hh S A) fun b ↦ ?_
  exact raw_pool_small pm pq room ok _ _ _ A sparse
    (fun j ↦ tests (b,j)) (fun j ↦ extra (b,j))

theorem raw_share (secure : WithRegistration S q reveal (rawOwnerTests pm pq u G hh S A))
    (extra : ∀ j, RandomBits.Unary.Root S.S S.T q S.e (ownerRoot pm pq u G hh S A j))
    (paired : Share.Paired (rawLaw hh S A) A.d p) :
    WindowSmall q (Share.total (rawLaw hh S A) A.d (Spot.portion A.d p) G (rawScore hh S A)) := by
  obtain ⟨core,sparse⟩ := (withRegistration_iff ok.bits).mp secure
  exact (raw_controlled pm pq room ok u G A read sparse (Checks.of_core core) extra).full
    (raw_dominated hh S A) paired

theorem raw_share_cut (secure : WithRegistration S q reveal (rawOwnerTests pm pq u G hh S A))
    (extra : ∀ j, RandomBits.Unary.Root S.S S.T q S.e (ownerRoot pm pq u G hh S A j)) :
    ∃ R, Growing R ∧ UniformSmall (Share.agreement (rawLaw hh S A) A.d (Share.rest (rawLaw hh S A) A.d p R)) ∧
      WindowSmall q (Share.total (rawLaw hh S A) A.d (Share.taken (rawLaw hh S A) A.d p R) G (rawScore hh S A)) := by
  obtain ⟨core,sparse⟩ := (withRegistration_iff ok.bits).mp secure
  exact (raw_controlled pm pq room ok u G A read sparse (Checks.of_core core) extra).cut

end

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
