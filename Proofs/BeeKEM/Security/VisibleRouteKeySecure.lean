module

public import Proofs.BeeKEM.Security.VisibleRouteSchedule
public import Proofs.BeeKEM.Security.VisibleRouteUnmoved

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads.Wallet

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Oracle
open Oracle.RandomBits (clipped)
open Phase.Private.Window
open FrontierBound (risk)
open Residual (magnitude)
open Transfer.Supported.UniformTests.Certificates.Local

variable {P : Nat → Suite} {bits m q h r : Nat → Nat} {σ : Nat → Type}
    {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}
    {z k d : Nat}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}

variable (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast) (pr : PolyBound r)
    (ph : PolyBound h) (small : Negligible S.honestError)
    {fill : ∀ z, (P z).SK}

open VisibleRoute.Secret (player flexValue rawValue)
include pm pq room ok pr

section
variable (sec : WithRegistration S q reveal (ByRequest.Static.flex pm pq S))
include sec

theorem flex_public_schedule (w : Pinned.Schedule q) (ready : FlexFast T) (d₀ : 3 ≤ d)
    (good : ∀ z (j : Fin (Phase.Private.count r z)) bit ω,
      let t := Endpoint.run (generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z))
          (Derived.transform (S.enc z) (S.decode z))
          (fun x ↦ player (fill z) 0 (flexPlayer T j.val z (Derived.tags x))) (w.win z) bit ω
      check (q z) d (w.win z) t) :
    Negligible fun z ↦ ENNReal.ofReal |flexValue hh S fill T z (w.win z) 0| := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have fast := VisibleRoute.flex_fast pq (PublicKeys.flex_fast pq ready fill w)
  apply Negligible.mono (flex_schedule (hh := hh) pm pq room ok pr sec w fast d₀ ?_)
  · intro z
    rw [Phase.Private.flex_eq,magnitude,VisibleRoute.Secret.flex_base]
  intro z j bit ω
  simp only [VisibleRoute.flex_player,PublicKeys.flex_player,VisibleRoute.Secret.endpoint]
  exact ⟨VisibleRoute.visible _,(check_project _).mpr (good z j bit ω)⟩

include ph small

theorem flex_public (ready : FlexFast T) (stable : VisibleRoute.Secret.FlexStable fill T)
    (d₀ : 3 ≤ d)
    (good : ∀ z k, 1 ≤ k → k ≤ q z+2 →
      ∀ (j : Fin (Phase.Private.count r z)) bit ω,
        let t := Endpoint.run (generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z))
          (Derived.transform (S.enc z) (S.decode z))
          (fun x ↦ flexPlayer T j.val z (Derived.tags x)) k bit ω
        check (q z) d k t) : FlexSecure hh S T := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  apply Transfer.Supported.flex_finish pm pq room ph small
  apply flex_peak
  intro w
  apply Negligible.mono (flex_public_schedule (hh := hh) (fill := fill) pm pq room ok pr sec
    w ready d₀ ?_)
  · intro z
    rw [Phase.Private.flex_eq,magnitude,stable.value hh S (w.pos z)]
  intro z j bit ω
  simp only [Endpoint.run,stable.actual _ _ (w.pos z)]
  exact good z _ (w.pos z) (w.cap z) j bit ω

theorem flex_public_nine (ready : FlexFast T) (stable : VisibleRoute.Secret.FlexStable fill T)
    (few : ∀ z, q z ≤ 8) : FlexSecure hh S T :=
  flex_public pm pq room ok pr ph small sec ready stable le_rfl
    fun z _ _ _ _ _ _ _ _ ↦ Or.inl (few z)

end

section
variable (sec : WithRegistration S q reveal (ByRequest.Static.raw pm pq S))
    (out : ∀ J : ByRequest.Static.RawRun P bits pm pq,
      RandomBits.Unary.Root S.S S.T q S.e (ByRequest.Static.root pm pq S J))
include sec out

theorem raw_public_schedule (w : Pinned.Schedule q) (ready : RawFast q A) (d₀ : 3 ≤ d)
    (good : ∀ z (j : Fin (Phase.Private.count r z)) bit ω,
      let t := Endpoint.run (generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z))
          Data.unchanged (fun _ ↦ player (fill z) 0 (rawPlayer q A j.val z)) (w.win z) bit ω
      check (q z) d (w.win z) t) :
    Negligible fun z ↦ ENNReal.ofReal |rawValue hh S fill A q z (w.win z) 0| := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have fast := VisibleRoute.raw_fast pq (PublicKeys.raw_fast pq ready fill w)
  apply Negligible.mono (raw_schedule (hh := hh) pm pq room ok pr sec out w fast d₀ ?_)
  · intro z
    rw [Phase.Private.raw_eq,magnitude,VisibleRoute.Secret.raw_base]
  intro z j bit ω
  simp only [VisibleRoute.raw_player,PublicKeys.raw_player,VisibleRoute.Secret.endpoint]
  exact ⟨VisibleRoute.visible _,(check_project _).mpr (good z j bit ω)⟩

include ph small

theorem raw_public (ready : RawFast q A) (stable : VisibleRoute.Secret.RawStable fill q A)
    (d₀ : 3 ≤ d)
    (good : ∀ z k, 1 ≤ k → k ≤ q z+2 →
      ∀ (j : Fin (Phase.Private.count r z)) bit ω,
        let t := Endpoint.run (generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z))
          Data.unchanged (fun _ ↦ rawPlayer q A j.val z) k bit ω
        check (q z) d k t) : RawSecure hh S A q := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  apply Transfer.Supported.raw_finish pm pq room ph small
  apply raw_peak
  intro w
  apply Negligible.mono (raw_public_schedule (hh := hh) (fill := fill) pm pq room ok pr sec out
    w ready d₀ ?_)
  · intro z
    rw [Phase.Private.raw_eq,magnitude,stable.value hh S (w.pos z)]
  intro z j bit ω
  simp only [Endpoint.run,stable.actual _ _ (w.pos z)]
  exact good z _ (w.pos z) (w.cap z) j bit ω

theorem raw_public_nine (ready : RawFast q A) (stable : VisibleRoute.Secret.RawStable fill q A)
    (few : ∀ z, q z ≤ 8) : RawSecure hh S A q :=
  raw_public pm pq room ok pr ph small sec out ready stable le_rfl
    fun z _ _ _ _ _ _ _ _ ↦ Or.inl (few z)

end

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads.Wallet
