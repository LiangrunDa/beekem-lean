module

public import Proofs.BeeKEM.Security.SelectLevelsVeilPathTarget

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

include pm pq pr ok

theorem flex_lift (fast : FlexFast T)
    (check : ∀ B : FlexCase P bits m q, Paths.FlexFrom T B.player →
      UniformSmall (flexKI S hh B.player)) :
    UniformSmall (flexKI S hh T) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  apply UniformSmall.iff_schedules.mpr
  intro w pos
  obtain ⟨d,τ,B,ready,one,sub,le⟩ := Paths.flex_reduce S hh w ok.bits pm pq pr fast
  have bound := check ⟨τ,d,B,ready,one⟩ sub
  exact (((bound.schedule w pos).mul_poly (Target.factor_poly pm pq))).mono le

section
variable (secure : Paper.Menu.Core S q reveal (flexWallet (.initial m q) (Varying.positive q) S))
include secure
include room

theorem flex_no_requests (fast : FlexFast T)
    (never : ∀ z i ids, NeverCompromise (flexPlayer T i z ids)) :
    UniformSmall (flexKI S hh T) := by
  refine flex_lift pm pq ok pr fast fun B sub ↦ ?_
  exact flex_never pm pq room ok secure B fun z ids ↦ sub.never never z 0 ids

include ph small in
theorem flex_no_requests_secure (fast : FlexFast T)
    (never : ∀ z i ids, NeverCompromise (flexPlayer T i z ids)) :
    FlexSecure hh S T :=
  flex_of_height hh hh S room room pm pq ph small T
    (flex_no_requests pm pq room ok pr secure fast never)

end

theorem raw_lift (fast : RawFast q A)
    (check : ∀ B : RawCase P bits m q, Paths.RawFrom q A B.player →
      UniformSmall (rawKI S hh B.player q)) :
    UniformSmall (rawKI S hh A q) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  apply UniformSmall.iff_schedules.mpr
  intro w pos
  obtain ⟨d,τ,B,ready,one,sub,le⟩ := Paths.raw_reduce S hh w ok.bits pm pq pr fast
  have bound := check ⟨τ,d,B,ready,one⟩ sub
  exact (((bound.schedule w pos).mul_poly (Target.factor_poly pm pq))).mono le

section
variable (secure : Paper.Menu.Core S q reveal (rawWallet (.initial m q) (Varying.positive q) S))
    (extra : ∀ A, RandomBits.Unary.Root S.S S.T q S.e
      (walletRoot (.initial m q) (Varying.positive q) S A))
include secure extra
include room

theorem raw_no_requests (fast : RawFast q A)
    (never : ∀ z i, NeverCompromise (rawPlayer q A i z)) :
    UniformSmall (rawKI S hh A q) := by
  refine raw_lift pm pq ok pr fast fun B sub ↦ ?_
  exact raw_never pm pq room ok secure extra B fun z ↦ sub.never never z 0

include ph small in
theorem raw_no_requests_secure (fast : RawFast q A)
    (never : ∀ z i, NeverCompromise (rawPlayer q A i z)) :
    RawSecure hh S A q :=
  raw_of_height hh hh S room room pm pq ph small A
    (raw_no_requests pm pq room ok pr secure extra fast never)

end

end Disclosure

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
