module

public import Proofs.BeeKEM.Security.PhasePrivateSingleVote

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Private.Single

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select
open Lottery.Retry (mean)
open Wide.Select.Meter (Actor)
open Cost (Tick)
open Residual (Amount magnitude)
open Oracle.RandomBits (clipped)
open Learning.BatchFit.Prune.Sampling (Setup)
open Window
open Window.Sampler.Bucket (half up down half_poly)

variable {P : Nat → Suite} {bits m q h r N : Nat → Nat} {σ : Nat → Type}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable (hh : ∀ z, 0 < h z) (S : Setup P bits) (m q s : Nat → Nat)

def PlainWin : Prop :=
  ∀ {σ : Nat → Type} (A : Original P bits m σ s), RawFast q A → RawOnce q A →
    UniformSmall (rawExcess S hh A q)

def TaggedWin : Prop :=
  ∀ {σ : Nat → Type} (T : Tagged P bits m q σ s), FlexFast T → FlexOnce T →
    UniformSmall (flexExcess S hh T)

variable {hh S m q s}

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable (pq : PolyBound q)
include pq

theorem PlainWin.ki (ok : PlainWin hh S m q s) : Plain hh S m q s := by
  intro σ A active one
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  exact raw_vote A S hh pq active fun B cheap cut ↦ ok B cheap (cut.once one)

theorem TaggedWin.ki (ok : TaggedWin hh S m q s) : DerivedOnly hh S m q s := by
  intro σ T active one
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  exact flex_vote T S hh pq active fun B cheap cut ↦ ok B cheap (cut.once one)

variable (pb : PolyBound bits) (pm : PolyBound m) (ph : PolyBound h)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (small : Negligible S.honestError)
include pb pm ph room small

theorem raw_win : RawAll hh S m q ↔ PlainWin hh S m q (fun _ ↦ 0) := by
  refine ⟨fun ok {_} A active _ ↦ (ok (PolyBound.const 0) A active).2.2,fun ok ↦ ?_⟩
  exact (raw_all pb pq pm ph room small).mpr (ok.ki pq)

theorem flex_win : FlexAll hh S m q ↔ TaggedWin hh S m q (fun _ ↦ 0) := by
  refine ⟨fun ok {_} T active _ ↦ (ok (PolyBound.const 0) T active).2.2,fun ok ↦ ?_⟩
  exact (flex_all pb pq pm ph room small).mpr (ok.ki pq)

end Proofs.BeeKEM.Security.Live.Phase.Private.Single
