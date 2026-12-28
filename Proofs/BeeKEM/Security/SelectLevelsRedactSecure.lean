module

public import Proofs.BeeKEM.Security.SelectLevelsRedactZero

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

namespace Disclosure

open Agreement
open Pinned (Schedule)

namespace PublicKeys

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z)
    (ok : S.Fast) (small : Negligible S.honestError)
variable {r : Nat → Nat}
    {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}
    (pr : PolyBound r)

include pm pq room ok pr

section
variable (secure : Paper.Menu.Core S q reveal (flexWallet (.initial m q) (Varying.positive q) S))
include secure

theorem flex_base (fast : FlexFast T) :
    WindowSmall q (fun z k ↦ flexValue hh S T z k (Veil.quiet _)) := by
  apply Pinned.along
  intro w
  have bound := Disclosure.flex_empty (hh := hh) pm pq room ok pr secure
    (flex_fast pq fast S.fill w)
  simpa only [magnitude,flex_value] using bound.schedule w.win w.pos

theorem flex_ki (fast : FlexFast T)
    (each : Disclosure.Single (flexValue hh S T) q) : UniformSmall (flexKI S hh T) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.flex_eq]
  refine transfer pq each ?_ (flex_last hh S T) (flex_capped hh S T)
  simpa only [atRow,flexValue,Redact.start] using
    flex_base (hh := hh) pm pq room ok pr secure fast

include ph small

theorem flex_secure (fast : FlexFast T)
    (each : Disclosure.Single (flexValue hh S T) q) : FlexSecure hh S T :=
  flex_of_height hh hh S room room pm pq ph small T
    (flex_ki pm pq room ok pr secure fast each)

theorem flex_independent (fast : FlexFast T)
    (blind : ∀ z i ids, Redact.Independent (flexPlayer T i z ids)) :
    FlexSecure hh S T :=
  flex_secure pm pq ph room ok small pr secure fast (flex_zero hh S blind)

theorem flex_public (fast : FlexFast T)
    (only : ∀ z i ids, Redact.PublicOnly ((fix T i z) ids).value (q z+1)) :
    FlexSecure hh S T :=
  flex_independent pm pq ph room ok small pr secure fast fun z i ids ↦
    (only z i ids).independent

end

section
variable (secure : Paper.Menu.Core S q reveal (rawWallet (.initial m q) (Varying.positive q) S))
    (extra : ∀ A, RandomBits.Unary.Root S.S S.T q S.e
      (walletRoot (.initial m q) (Varying.positive q) S A))
include secure extra

theorem raw_base (fast : RawFast q A) :
    WindowSmall q (fun z k ↦ rawValue hh S q A z k (Veil.quiet _)) := by
  apply Pinned.along
  intro w
  have bound := Disclosure.raw_empty (hh := hh) pm pq room ok pr secure extra
    (raw_fast pq fast S.fill w)
  simpa only [magnitude,raw_value] using bound.schedule w.win w.pos

theorem raw_ki (fast : RawFast q A)
    (each : Disclosure.Single (rawValue hh S q A) q) : UniformSmall (rawKI S hh A q) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.raw_eq]
  refine transfer pq each ?_ (raw_last hh S A) (raw_capped hh S A)
  simpa only [atRow,rawValue,Redact.start] using
    raw_base (hh := hh) pm pq room ok pr secure extra fast

include ph small

theorem raw_secure (fast : RawFast q A)
    (each : Disclosure.Single (rawValue hh S q A) q) : RawSecure hh S A q :=
  raw_of_height hh hh S room room pm pq ph small A
    (raw_ki pm pq room ok pr secure extra fast each)

theorem raw_independent (fast : RawFast q A)
    (blind : ∀ z i, Redact.Independent (rawPlayer q A i z)) :
    RawSecure hh S A q :=
  raw_secure pm pq ph room ok small pr secure extra fast (raw_zero hh S blind)

theorem raw_public (fast : RawFast q A)
    (only : ∀ z i, Redact.PublicOnly (fix A i z) (q z+1)) :
    RawSecure hh S A q :=
  raw_independent pm pq ph room ok small pr secure extra fast fun z i ↦
    (only z i).independent

end

end PublicKeys

end Disclosure

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
