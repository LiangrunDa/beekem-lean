module

public import Proofs.BeeKEM.Security.SelectLevelsVolumesRare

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

open Attention (Isolated)
open Exclusion (Prior)
open TurnEvents (pending)

include ph small

theorem flex_volume_residue (D : FlexCase P bits m q → Nat → Prior m q)
    (secure : WithRegistration S q reveal (fun x : FlexCase P bits m q × Nat ↦
      flexGreedy pq hh S x.1 x.2)) :
    ∃ (U : FlexCase P bits m q → Nat → Nat) (p : FlexCase P bits m q → PublicEvent m),
      (∀ T, Growing (U T)) ∧
      (∀ T, Isolated bits T.d (flexMass hh S T) (p T)) ∧
      (∀ T, Exclusion.pointwise T.d (D T) (U T) (p T)) ∧
      (∀ T, Prefixes.rare T.d (U T) (p T)) ∧
      (∀ T, LayerBooks.rare T.d (U T) (p T)) ∧
      (∀ T, HistBooks.rare T.d (U T) (p T)) ∧
      (∀ T, VolumeBooks.rare T.d (U T) (p T)) ∧
      (∀ T, Residual.Close (totalFlex hh S T.player)
        (fun z k ↦ flexEvent hh S T (pending T.d (p T)) z (clipped q z k))) ∧
      (FlexAll hh S m q ↔ ∀ T, WindowSmall q (flexEvent hh S T (pending T.d (p T)))) := by
  obtain ⟨core,sparse⟩ := (withRegistration_iff ok.bits).mp secure
  choose U p rise iso few close using fun T : FlexCase P bits m q ↦
    flex_exclude pm pq room ok T _ (VolumeBooks.tests_common pm pq T.d (D T)) sparse
      (fun b ↦ Checks.of_core core (T,b))
  have final : ∀ T, Residual.Close (totalFlex hh S T.player)
      (fun z k ↦ flexEvent hh S T (pending T.d (p T)) z (clipped q z k)) :=
    fun T ↦ close_trans (close T) (flex_turn_close pm pq room sparse T (iso T))
  exact ⟨U,p,rise,iso,fun T ↦ (VolumeBooks.conditions (few T) (iso T).1).1,
    fun T ↦ (VolumeBooks.conditions (few T) (iso T).1).2.1,
    fun T ↦ (VolumeBooks.conditions (few T) (iso T).1).2.2.1,
    fun T ↦ (VolumeBooks.conditions (few T) (iso T).1).2.2.2.1,
    fun T ↦ (VolumeBooks.conditions (few T) (iso T).1).2.2.2.2,final,
    (Target.flex_all pm ok.bits pq ph room small).trans
      (flex_test_close (fun T ↦ flexEvent hh S T (pending T.d (p T))) final)⟩

theorem raw_volume_residue (D : RawCase P bits m q → Nat → Prior m q)
    (secure : WithRegistration S q reveal (fun x : RawCase P bits m q × Nat ↦
      rawGreedy pq hh S x.1 x.2))
    (extra : ∀ (A : RawCase P bits m q) (b : Nat),
      RandomBits.Unary.Root S.S S.T q S.e (greedyRoot pq hh S A b)) :
    ∃ (U : RawCase P bits m q → Nat → Nat) (p : RawCase P bits m q → PublicEvent m),
      (∀ A, Growing (U A)) ∧
      (∀ A, Isolated bits A.d (rawMass hh S A) (p A)) ∧
      (∀ A, Exclusion.pointwise A.d (D A) (U A) (p A)) ∧
      (∀ A, Prefixes.rare A.d (U A) (p A)) ∧
      (∀ A, LayerBooks.rare A.d (U A) (p A)) ∧
      (∀ A, HistBooks.rare A.d (U A) (p A)) ∧
      (∀ A, VolumeBooks.rare A.d (U A) (p A)) ∧
      (∀ A, Residual.Close (totalRaw m q h hh S A.player)
        (fun z k ↦ rawEvent hh S A (pending A.d (p A)) z (clipped q z k))) ∧
      (RawAll hh S m q ↔ ∀ A, WindowSmall q (rawEvent hh S A (pending A.d (p A)))) := by
  obtain ⟨core,sparse⟩ := (withRegistration_iff ok.bits).mp secure
  choose U p rise iso few close using fun A : RawCase P bits m q ↦
    raw_exclude pm pq room ok A _ (VolumeBooks.tests_common pm pq A.d (D A)) sparse
      (fun b ↦ Checks.of_core core (A,b)) (extra A)
  have final : ∀ A, Residual.Close (totalRaw m q h hh S A.player)
      (fun z k ↦ rawEvent hh S A (pending A.d (p A)) z (clipped q z k)) :=
    fun A ↦ close_trans (close A) (raw_turn_close pm pq room sparse A (iso A))
  exact ⟨U,p,rise,iso,fun A ↦ (VolumeBooks.conditions (few A) (iso A).1).1,
    fun A ↦ (VolumeBooks.conditions (few A) (iso A).1).2.1,
    fun A ↦ (VolumeBooks.conditions (few A) (iso A).1).2.2.1,
    fun A ↦ (VolumeBooks.conditions (few A) (iso A).1).2.2.2.1,
    fun A ↦ (VolumeBooks.conditions (few A) (iso A).1).2.2.2.2,final,
    (Target.raw_all pm ok.bits pq ph room small).trans
      (raw_test_close (fun A ↦ rawEvent hh S A (pending A.d (p A))) final)⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
