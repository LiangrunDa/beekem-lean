module

public import Proofs.BeeKEM.Security.PhasePrivateContinuation
public import Proofs.BeeKEM.Security.PhasePrivateSecure

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Private

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select
open Wide.Select.Meter (Actor)
open Cost (Tick)
open Learning.BatchFit.Prune.Sampling (Setup)
open Live.Monitor (Policy)

variable {P : Nat → Suite} {bits m q h r : Nat → Nat} {σ τ : Nat → Type}

open Residual (Amount magnitude Close)
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    (F : Policies P bits m τ)
    (S : Setup P bits) (hh : ∀ z, 0 < h z)
    (A : Original P bits m σ r) (T : Tagged P bits m q σ r)

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

open Oracle
open Learning.BatchFit.Prune
open Phase.Auto (Cuts)
open Grouped.Meter (Schedules Timely)
open FixedCoins (Algorithms)

variable {N unit : Nat → Nat} {ι : Type*} {J : Cuts q N} {U : Algorithms ι bits m q N}
    (D : Schedules J) (room : ∀ z, Nat.clog 2 (q z+2) < h z)
    (ok : S.Fast) (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (pn : PolyBound N) (pr : PolyBound r) (pu : PolyBound unit) (load : Timely D)
    (st : ∀ j d, RandomBits.SameTraining (U j d).plan J P h)
    (pay : Affordable q F) (correct : Negligible S.error)

include ok pm pq ph pn pr pu load st pay correct

theorem raw_guarded
    (hk : ∀ b, RandomBits.Unary.HKR S.S S.T q (RandomBits.RoundTrip.includeTest S.T S.e
      (RandomBits.Original.sharedClass S.T (raw D hh S room (rawGuard F A q b) U unit))))
    (se : ∀ b, RandomBits.Unary.CPA S.S S.T q (Atomic.length P bits)
      (RandomBits.Original.encryptionClass S.T (raw D hh S room (rawGuard F A q b) U unit)))
    (out : ∀ b, RandomBits.Unary.Root S.S S.T q S.e
      (RandomBits.Original.publicClass S.T (raw D hh S room (rawGuard F A q b) U unit)))
    (active : RawFast q A)
    (scope : ∀ b, Covered r U J hh S.K S.e S.S
      (fun _ ↦ Data.unchanged) (fun i z _ ↦ rawPlayer q (rawGuard F A q b) i z))
    (rare : UniformSmall (rawEarly F S hh A q)) :
    RawSecure hh S A q := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have adv := raw_early F S hh A rare fun b ↦
    (raw_secure D hh S room (rawGuard F A q b) ok pm pq ph pn pr pu load st correct
      (hk b) (se b) (out b) (active.guard pay b) (scope b)).1
  have rel := raw_reliable S hh A pm pq ph (fun z ↦ (room z).le)
    (S.from_hkr ok pq (hk false) correct)
  exact ⟨adv,rel,raw_score S hh A adv rel⟩

theorem flex_guarded
    (hk : ∀ b, RandomBits.Unary.HKR S.S S.T q (RandomBits.RoundTrip.includeTest S.T S.e
      (RandomBits.Tagged.sharedClass S.T (flex D hh S room (flexGuard F T b) U unit))))
    (se : ∀ b, RandomBits.Unary.CPA S.S S.T q (Atomic.length P bits)
      (RandomBits.Tagged.encryptionClass S.T (flex D hh S room (flexGuard F T b) U unit)))
    (active : FlexFast T)
    (scope : ∀ b, Covered r U J hh S.K S.e S.S
      (fun z ↦ Derived.transform (S.enc z) (S.decode z)) (flexPlayer (flexGuard F T b)))
    (rare : UniformSmall (flexEarly F S hh T)) :
    FlexSecure hh S T := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have adv := flex_early F S hh T rare fun b ↦
    (flex_secure D hh S room (flexGuard F T b) ok pm pq ph pn pr pu load st correct
      (hk b) (se b) (active.guard pay b) (scope b)).1
  have rel := flex_reliable S hh T pm pq ph (fun z ↦ (room z).le)
    (S.from_hkr ok pq (hk false) correct)
  exact ⟨adv,rel,flex_score S hh T adv rel⟩

end Proofs.BeeKEM.Security.Live.Phase.Private
