module

public import Proofs.BeeKEM.Security.PhasePrivateSingleRouteBound

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Private.Single.Route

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

variable {P : Nat → Suite} {bits m q h r : Nat → Nat} {σ X I : Nat → Type}
    {F : Plans P bits m X I}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable (hh : ∀ z, 0 < h z) (S : Setup P bits) (q : Nat → Nat) (F : Plans P bits m X I)

def RawWin : Prop :=
  ∀ (d : ∀ z, I z) {σ : Nat → Type} (A : Original P bits m σ (fun _ ↦ 0)),
    RawFast q A → RawOnce q A → RawLocked F d q A → UniformSmall (rawExcess S hh A q)

def FlexWin : Prop :=
  ∀ (d : ∀ z, I z) {σ : Nat → Type} (T : Tagged P bits m q σ (fun _ ↦ 0)),
    FlexFast T → FlexOnce T → FlexLocked F d T → UniformSmall (flexExcess S hh T)

variable {hh S q F}
    [∀ z, DecidableEq (I z)] [∀ z, Fintype (I z)] [∀ z, Nonempty (I z)]

section

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable (pq : PolyBound q)
include pq
omit [∀ z, DecidableEq (I z)] [∀ z, Fintype (I z)] [∀ z, Nonempty (I z)]

theorem RawWin.ki (ok : RawWin hh S q F) : RawTest hh S q F := by
  intro d σ A ready one lock
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  exact raw_vote A S hh pq ready fun B fee c ↦ ok d B fee (c.once one)
    (raw_cut F A d c lock)

theorem FlexWin.ki (ok : FlexWin hh S q F) : FlexTest hh S q F := by
  intro d σ T ready one lock
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  exact flex_vote T S hh pq ready fun B fee c ↦ ok d B fee (c.once one)
    (flex_cut F T d c lock)

end

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable (fast : Fast q F) (pb : PolyBound bits) (pq : PolyBound q)
include fast pb pq

theorem raw_ki_iff :
    (∀ {r : Nat → Nat}, PolyBound r → Binary.Universal.PlainKI hh S m q r) ↔
      RawTest hh S q F :=
  (Single.raw_ki_iff pb pq).trans (raw_iff fast)

theorem flex_ki_iff :
    (∀ {r : Nat → Nat}, PolyBound r → Binary.Universal.TaggedKI hh S m q r) ↔
      FlexTest hh S q F :=
  (Single.flex_ki_iff pb pq).trans (flex_iff fast)

variable (pm : PolyBound m) (ph : PolyBound h)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (small : Negligible S.honestError)
include pm ph room small

theorem raw_all : RawAll hh S m q ↔ RawTest hh S q F :=
  (Single.raw_all pb pq pm ph room small).trans (raw_iff fast)

theorem flex_all : FlexAll hh S m q ↔ FlexTest hh S q F :=
  (Single.flex_all pb pq pm ph room small).trans (flex_iff fast)

theorem raw_win : RawAll hh S m q ↔ RawWin hh S q F :=
  ⟨fun ok _ {_} A active _ _ ↦ (ok (PolyBound.const 0) A active).2.2,
    fun win ↦ (raw_all fast pb pq pm ph room small).mpr (win.ki pq)⟩

theorem flex_win : FlexAll hh S m q ↔ FlexWin hh S q F :=
  ⟨fun ok _ {_} T active _ _ ↦ (ok (PolyBound.const 0) T active).2.2,
    fun win ↦ (flex_all fast pb pq pm ph room small).mpr (win.ki pq)⟩

end Proofs.BeeKEM.Security.Live.Phase.Private.Single.Route
