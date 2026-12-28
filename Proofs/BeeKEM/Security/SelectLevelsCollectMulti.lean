module

public import Proofs.BeeKEM.Security.SelectLevelsCollectBase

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

namespace Stored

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
variable (secure : Paper.Menu.Core S (doubled q) reveal
      (flexWallet (.initial m (doubled q)) (Varying.positive (doubled q)) S))
include secure

theorem flex_many (fast : FlexFast T) (c : Distinct.Rank q)
    (before : ∀ z i ids, LateKeys.Ceiling ((c z).val+1) (flexPlayer T i z ids))
    (good : ∀ z i ids, Collect.Respects ((c z).val+1) (flexPlayer T i z ids)) :
    UniformSmall (flexKI S hh T) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable

  rw [Phase.Private.flex_eq]
  exact Timely.lift_small q
    (flex_base pm pq room ok pr secure fast c before)
    (flex_strip hh S c good) (Disclosure.flex_capped hh S T)

include ph small in
theorem flex_multi (fast : FlexFast T) (c : Distinct.Rank q)
    (before : ∀ z i ids, LateKeys.Ceiling ((c z).val+1) (flexPlayer T i z ids))
    (check : ∀ z i ids, Collect.Local ((fix T i z) ids).value ((c z).val+1) (q z+1)) :
    FlexSecure hh S T :=
  flex_of_height hh hh S room room pm pq ph small T
    (flex_many pm pq room ok pr secure fast c before (fun z i ids ↦ (check z i ids).respects))

end

section
variable (secure : Paper.Menu.Core S (doubled q) reveal
      (rawWallet (.initial m (doubled q)) (Varying.positive (doubled q)) S))
    (extra : ∀ A, RandomBits.Unary.Root S.S S.T (doubled q) S.e
      (walletRoot (.initial m (doubled q)) (Varying.positive (doubled q)) S A))
include secure extra

theorem raw_many (fast : RawFast q A) (c : Distinct.Rank q)
    (before : ∀ z i, LateKeys.Ceiling ((c z).val+1) (rawPlayer q A i z))
    (good : ∀ z i, Collect.Respects ((c z).val+1) (rawPlayer q A i z)) :
    UniformSmall (rawKI S hh A q) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable

  rw [Phase.Private.raw_eq]
  exact Timely.lift_small q
    (raw_base pm pq room ok pr secure extra fast c before)
    (raw_strip hh S c good) (Disclosure.raw_capped hh S A)

include ph small in
theorem raw_multi (fast : RawFast q A) (c : Distinct.Rank q)
    (before : ∀ z i, LateKeys.Ceiling ((c z).val+1) (rawPlayer q A i z))
    (check : ∀ z i, Collect.Local (fix A i z) ((c z).val+1) (q z+1)) :
    RawSecure hh S A q :=
  raw_of_height hh hh S room room pm pq ph small A
    (raw_many pm pq room ok pr secure extra fast c before (fun z i ↦ (check z i).respects))

end

end Stored

end Disclosure

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
