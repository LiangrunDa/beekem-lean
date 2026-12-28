module

public import Proofs.BeeKEM.Security.SelectLevelsNarrowBase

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

namespace Shorter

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

theorem flex_many (fast : FlexFast T) (c : Distinct.Rank q)
    (before : ∀ z i ids, LateKeys.Ceiling ((c z).val+1) (flexPlayer T i z ids))
    (b : Nat → Nat) (hb : ∀ z, 0 < b z)
    (good : ∀ z i ids, Narrow.Respects ((c z).val+1) (b z) (flexPlayer T i z ids)) :
    UniformSmall (flexKI S hh T) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable

  rw [Phase.Private.flex_eq]
  exact Timely.lift_small q
    (flex_base pm pq room ok pr secure fast c before b hb)
    (flex_strip hh S c b good) (Disclosure.flex_capped hh S T)

include ph small in
theorem flex_multi (fast : FlexFast T) (c : Distinct.Rank q)
    (before : ∀ z i ids, LateKeys.Ceiling ((c z).val+1) (flexPlayer T i z ids))
    (b : Nat → Nat) (hb : ∀ z, 0 < b z)
    (check : ∀ z i ids, Narrow.Local ((fix T i z) ids).value (q z+1) ((c z).val+1) (b z)) :
    FlexSecure hh S T :=
  flex_of_height hh hh S room room pm pq ph small T
    (flex_many pm pq room ok pr secure fast c before b hb (fun z i ids ↦ (check z i ids).respects))

include ph small in
theorem flex_latest (fast : FlexFast T) (c : Distinct.Rank q)
    (before : ∀ z i ids, LateKeys.Ceiling ((c z).val+1) (flexPlayer T i z ids))
    (check : ∀ z i ids, Narrow.Latest ((fix T i z) ids).value (q z+1) ((c z).val+1)) :
    FlexSecure hh S T :=
  flex_multi pm pq ph room ok small pr secure fast c before
    (fun _ ↦ 1) (fun _ ↦ Nat.zero_lt_one) (fun z i ids ↦ (check z i ids).local)

end

section
variable (secure : Paper.Menu.Core S q reveal (rawWallet (.initial m q) (Varying.positive q) S))
    (extra : ∀ A, RandomBits.Unary.Root S.S S.T q S.e
      (walletRoot (.initial m q) (Varying.positive q) S A))
include secure extra

theorem raw_many (fast : RawFast q A) (c : Distinct.Rank q)
    (before : ∀ z i, LateKeys.Ceiling ((c z).val+1) (rawPlayer q A i z))
    (b : Nat → Nat) (hb : ∀ z, 0 < b z)
    (good : ∀ z i, Narrow.Respects ((c z).val+1) (b z) (rawPlayer q A i z)) :
    UniformSmall (rawKI S hh A q) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable

  rw [Phase.Private.raw_eq]
  exact Timely.lift_small q
    (raw_base pm pq room ok pr secure extra fast c before b hb)
    (raw_strip hh S c b good) (Disclosure.raw_capped hh S A)

include ph small in
theorem raw_multi (fast : RawFast q A) (c : Distinct.Rank q)
    (before : ∀ z i, LateKeys.Ceiling ((c z).val+1) (rawPlayer q A i z))
    (b : Nat → Nat) (hb : ∀ z, 0 < b z)
    (check : ∀ z i, Narrow.Local (fix A i z) (q z+1) ((c z).val+1) (b z)) :
    RawSecure hh S A q :=
  raw_of_height hh hh S room room pm pq ph small A
    (raw_many pm pq room ok pr secure extra fast c before b hb (fun z i ↦ (check z i).respects))

include ph small in
theorem raw_latest (fast : RawFast q A) (c : Distinct.Rank q)
    (before : ∀ z i, LateKeys.Ceiling ((c z).val+1) (rawPlayer q A i z))
    (check : ∀ z i, Narrow.Latest (fix A i z) (q z+1) ((c z).val+1)) :
    RawSecure hh S A q :=
  raw_multi pm pq ph room ok small pr secure extra fast c before
    (fun _ ↦ 1) (fun _ ↦ Nat.zero_lt_one) (fun z i ↦ (check z i).local)

end

end Shorter

end Disclosure

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
