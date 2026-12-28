module

public import Proofs.BeeKEM.Security.SelectLevelsLateKeysZero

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

namespace Timely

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

theorem flex_along (fast : FlexFast T) (w : Schedule q) (c : Distinct.Rank q)
    (safe : ∀ z i ids, LateKeys.Within (w.win z) (c z) (flexPlayer T i z ids)) :
    Negligible (fun z ↦ ENNReal.ofReal |totalFlex hh S T z (w.win z)|) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable

  obtain ⟨d,τ,B,ready,one,sub,le⟩ :=
    Paths.flex_reduce S hh w.win ok.bits pm pq pr fast
  have bound := flex_within (hh := hh) pm pq room ok secure
    ⟨τ,d,B,ready,one⟩ w c (by
      intro z ids
      obtain ⟨i,h⟩ := sub z 0
      exact (safe z i ids).paths (h ids))
  simp only [Phase.Private.flex_eq,magnitude] at le
  exact (bound.mul_poly (Target.factor_poly pm pq)).mono le

end

section
variable (secure : Paper.Menu.Core S q reveal (rawWallet (.initial m q) (Varying.positive q) S))
    (extra : ∀ A, RandomBits.Unary.Root S.S S.T q S.e
      (walletRoot (.initial m q) (Varying.positive q) S A))
include secure extra

theorem raw_along (fast : RawFast q A) (w : Schedule q) (c : Distinct.Rank q)
    (safe : ∀ z i, LateKeys.Within (w.win z) (c z) (rawPlayer q A i z)) :
    Negligible (fun z ↦ ENNReal.ofReal |totalRaw m q h hh S A z (w.win z)|) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable

  obtain ⟨d,τ,B,ready,one,sub,le⟩ :=
    Paths.raw_reduce S hh w.win ok.bits pm pq pr fast
  have bound := raw_within (hh := hh) pm pq room ok secure extra
    ⟨τ,d,B,ready,one⟩ w c (by
      intro z
      obtain ⟨i,h⟩ := sub z 0
      exact (safe z i).paths h)
  simp only [Phase.Private.raw_eq,magnitude] at le
  exact (bound.mul_poly (Target.factor_poly pm pq)).mono le

end

end Timely

end Disclosure

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
