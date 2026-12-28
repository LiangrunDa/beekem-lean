module

public import Proofs.BeeKEM.Security.VisibleRouteExtensionPlans

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads.ByRequest.Static

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Oracle
open Phase.Private.Window
open Residual (magnitude)
open Transfer.Supported.UniformTests.Certificates.Local

variable {P : Nat → Suite} {bits m q h r : Nat → Nat} {σ : Nat → Type}
    {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}

variable (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)
    (ph : PolyBound h) (small : Negligible S.honestError)
include pm pq room ok

section
variable (sec : WithRegistration S q reveal (ByRequest.Static.flex pm pq S))
include sec

theorem flex_ki (pr : PolyBound r) (ready : FlexFast T) :
    UniformSmall (flexKI S hh T) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  obtain ⟨B,speed,ext⟩ := VisibleRoute.Coherent.tagged hh S ready
  apply Wallet.flex_peak
  intro w
  refine (Wallet.flex_quiet (hh := hh) pm pq room ok pr sec w speed).mono fun z ↦ ?_
  rw [Phase.Private.flex_eq,magnitude,ext.value]

include ph small in
theorem flex_security : FlexAll hh S m q := by
  intro r pr σ T ready
  apply Transfer.Supported.flex_finish pm pq room ph small
  exact flex_ki pm pq room ok sec pr ready

end

section
variable (sec : WithRegistration S q reveal (ByRequest.Static.raw pm pq S))
    (out : ∀ J : ByRequest.Static.RawRun P bits pm pq,
      RandomBits.Unary.Root S.S S.T q S.e (ByRequest.Static.root pm pq S J))
include sec out

theorem raw_ki (pr : PolyBound r) (ready : RawFast q A) :
    UniformSmall (rawKI S hh A q) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  obtain ⟨B,speed,ext⟩ := VisibleRoute.Coherent.original hh S ready
  apply Wallet.raw_peak
  intro w
  refine (Wallet.raw_quiet (hh := hh) pm pq room ok pr sec out w speed).mono fun z ↦ ?_
  rw [Phase.Private.raw_eq,magnitude,ext.value]

include ph small in
theorem raw_security : RawAll hh S m q := by
  intro r pr σ A ready
  apply Transfer.Supported.raw_finish pm pq room ph small
  exact raw_ki pm pq room ok sec out pr ready

end

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads.ByRequest.Static
