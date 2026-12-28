module

public import Proofs.BeeKEM.Security.VisibleRouteAffordable

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads.Wallet

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Oracle
open Oracle.RandomBits (clipped)
open Phase.Private.Window
open Levels.Online
open Agreement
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
include pm pq room ok pr

open scoped ENNReal
open Pinned (Schedule)

variable (ph : PolyBound h) (small : Negligible S.honestError)

section
variable (sec : WithRegistration S q reveal (ByRequest.Static.flex pm pq S))
include sec

theorem flex_quiet (w : Schedule q) (ready : FlexFast T) :
    Negligible fun z ↦ ENNReal.ofReal |PublicKeys.flexValue hh S T z (w.win z)
      (Veil.quiet _)| := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have fast := Disclosure.flex_fast pq (PublicKeys.flex_fast pq ready S.fill w) (quiet m) w.win
  have low := flex_silent (hh := hh) pm pq room ok pr sec w fast (by
    intro z j ids
    rw [Disclosure.flex_player]
    exact Veil.never _)
  simpa only [Phase.Private.flex_eq,magnitude,Disclosure.flex_curve,quiet,PublicKeys.flex_value]
    using low

include ph small in
theorem flex_only (ready : FlexFast T) (only : ∀ z i ids, Redact.PublicOnly ((fix T i z) ids).value (q z+1)) :
    FlexSecure hh S T := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  apply Transfer.Supported.flex_finish pm pq room ph small
  apply flex_peak
  intro w
  apply Negligible.mono (flex_quiet (hh := hh) pm pq room ok pr sec w ready)
  intro z
  have same : ∀ i ids, Redact.Independent (flexPlayer T i z ids) :=
    fun i ids ↦ (only z i ids).independent
  simp only [Phase.Private.flex_eq,magnitude,totalFlex,Phase.Randomize.avg,
    Residual.flexTotal,PublicKeys.flexValue,show ∀ i ids,
      Redact.player (S.fill z) (Veil.quiet _) (flexPlayer T i z ids) =
        flexPlayer T i z ids from fun i ids ↦ same i ids _ _,le_refl]

end

section
variable (sec : WithRegistration S q reveal (ByRequest.Static.raw pm pq S))
    (out : ∀ J : ByRequest.Static.RawRun P bits pm pq,
      RandomBits.Unary.Root S.S S.T q S.e (ByRequest.Static.root pm pq S J))
include sec out

theorem raw_quiet (w : Schedule q) (ready : RawFast q A) :
    Negligible fun z ↦ ENNReal.ofReal |PublicKeys.rawValue hh S q A z (w.win z)
      (Veil.quiet _)| := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have fast := Disclosure.raw_fast pq (PublicKeys.raw_fast pq ready S.fill w) (quiet m) w.win
  have low := raw_silent (hh := hh) pm pq room ok pr sec out w fast (by
    intro z j
    rw [Disclosure.raw_player]
    exact Veil.never _)
  simpa only [Phase.Private.raw_eq,magnitude,Disclosure.raw_curve,quiet,PublicKeys.raw_value]
    using low

include ph small in
theorem raw_only (ready : RawFast q A) (only : ∀ z i, Redact.PublicOnly (fix A i z) (q z+1)) :
    RawSecure hh S A q := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  apply Transfer.Supported.raw_finish pm pq room ph small
  apply raw_peak
  intro w
  apply Negligible.mono (raw_quiet (hh := hh) pm pq room ok pr sec out w ready)
  intro z
  have same : ∀ i, Redact.Independent (rawPlayer q A i z) :=
    fun i ↦ (only z i).independent
  simp only [Phase.Private.raw_eq,magnitude,totalRaw,Phase.Randomize.avg,
    Residual.rawTotal,PublicKeys.rawValue,show ∀ i,
      Redact.player (S.fill z) (Veil.quiet _) (rawPlayer q A i z) =
        rawPlayer q A i z from fun i ↦ same i _ _,le_refl]

end

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads.Wallet
