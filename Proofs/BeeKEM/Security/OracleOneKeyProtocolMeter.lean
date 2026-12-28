module

public import Proofs.BeeKEM.Security.OracleOneKeySelectMeter
public import Proofs.BeeKEM.Security.OneKeyProtocol
public import Proofs.BeeKEM.Security.SelectCostRequired

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select

open MeasureTheory IdealSecret SingleChallenge Batch.Path

variable {P : Nat → Suite} {bits : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable {m q L : Nat → Nat} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit}

open Varying (height poly_height)

variable {unit p : Nat → Nat} {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (bits z)}
    {len : ∀ z, (P z).SK → Nat} {enc : ∀ z, (P z).DK → Bits (bits z)}

namespace OriginalOutput

variable {cert : RawGroups.Certificate P (Plain.Tapes P bits m q (height q)) bits
      (height q) (sizes m q (height q)) (budget q) L}
    {fastH : Oracle.OneKey.Programs P (Plain.CoinsAt P bits m q) → Prop}
    {fastE : Oracle.Single.Programs P (Plain.CoinsAt P bits m q) → Prop}
    {fastO : _root_.Proofs.BeeKEM.Security.Wave.Observers P bits (Plain.PublicAt P bits m q) → Prop}
    {allowed : Actors P bits m → Prop}
    (independent : ∀ z, (S z).root = ((S z).pairs.map Prod.fst).prod (S z).pairs)
    (lengths : ∀ z x y, len z x = len z y)
    (nike : Averaging.Secure (Oracle.OneKey.game (Raw.batch (Plain.inputs m q (height q) S bits) bits
      (height q) (sizes m q (height q)) len))
      (fun a ↦ fastH a ∧ Oracle.OneKey.Allowed a))
    (se : Averaging.Secure (Oracle.Single.game (Raw.batch (Plain.inputs m q (height q) S bits) bits
      (height q) (sizes m q (height q)) len))
      (fun a ↦ fastE a ∧ Oracle.Single.Allowed len a))
    (out : _root_.Proofs.BeeKEM.Security.Wave.OutputSecure (fun z ↦ (S z).root) e
      (fun z ↦ Raw.publicSide (Plain.inputs m q (height q) S bits z) (bits z) (height q z)
        (sizes m q (height q) z) (budget q z * L z * budget q z)) fastO)
    (pm : PolyBound m) (pq : PolyBound q) (pl : PolyBound L)
    (c : RawGroups.OneCovers cert unit fastH fastE fastO) (pu : PolyBound unit)
    (limits : ∀ A, allowed A → ∀ z, Game.QueryBound (A z) (q z+1))

include independent lengths nike se out pm pq pl c pu limits

theorem OneGames.of_meter {F : Strategies m q L} {cls : Meter.Classifiers F}
    (pp : PolyBound p) (cost : Meter.Bounded cls p)
    (valid : ∀ A, allowed A → cert _ (Meter.rawDevices F cls (Varying.positive q) e fill A pad)) :
    OneGames F e S fill pad len fastH fastE fastO allowed := by
  have ok := fun A ha ↦ c.permitted (V := Meter.rawDevices F cls (Varying.positive q) e fill A pad)
    (pq.add (PolyBound.const 1)) pl (poly_height pq) (sizes_poly pm pq (poly_height pq))
    (Meter.work_poly pm pq (poly_height pq) pp) pu (valid A ha)
    (Meter.rawBounded cost (limits A ha))
  exact ⟨independent, lengths, nike, se, out, fun A ha ↦ (ok A ha).1,
    fun A ha ↦ (ok A ha).2.1, fun A ha ↦ (ok A ha).2.2⟩

theorem OneGames.of_required (C : Meter.Menus m q L)
    (valid : ∀ A, allowed A → cert _
      (Meter.rawDevices (Meter.requiredPlans C) (Meter.requiredClassifiers C) (Varying.positive q) e
        fill A pad)) :
    OneGames (Meter.requiredPlans C) e S fill pad len fastH fastE fastO allowed :=
  OneGames.of_meter independent lengths nike se out pm pq pl c pu limits
    (Meter.required_poly pm pq pl) (Meter.required_bounded C) valid

end OriginalOutput

namespace DerivedOutput

variable {cert : Flex.Machine.Certificate P (Plain.Tapes P bits m q (height q)) bits
      (height q) (sizes m q (height q)) (groupedCount (budget q) L)}
    {fastH : Oracle.OneKey.Programs P (CoinsAt P bits m q) → Prop}
    {fastE : Oracle.Single.Programs P (CoinsAt P bits m q) → Prop}
    {allowed : Derived.Actors P bits m q → Prop}
    (independent : ∀ z, (S z).root = ((S z).pairs.map Prod.fst).prod (S z).pairs)
    (uniformKey : ∀ z, MeasurePreserving (enc z) (S z).keys (uniform (bits z)))
    (lengths : ∀ z x y, len z x = len z y)
    (nike : Averaging.Secure (Oracle.OneKey.game (Flex.batch (Plain.inputs m q (height q) S bits) bits
      (height q) (sizes m q (height q)) len))
      (fun a ↦ fastH a ∧ Oracle.OneKey.Allowed a))
    (se : Averaging.Secure (Oracle.Single.game (Flex.batch (Plain.inputs m q (height q) S bits) bits
      (height q) (sizes m q (height q)) len))
      (fun a ↦ fastE a ∧ Oracle.Single.Allowed len a))
    (pm : PolyBound m) (pq : PolyBound q) (pl : PolyBound L)
    (c : FlexGroups.OneCovers cert unit fastH fastE) (pu : PolyBound unit)
    (limits : ∀ A, allowed A → ∀ z t, Game.QueryBound (A z t) (q z+1))

include independent uniformKey lengths nike se pm pq pl c pu limits

theorem OneGames.of_meter {F : Strategies m q L} {cls : Meter.Classifiers F}
    (pp : PolyBound p) (cost : Meter.Bounded cls p)
    (valid : ∀ A, allowed A → cert _ (Meter.installed F cls (Varying.positive q) enc fill A pad)) :
    OneGames F S fill pad enc len fastH fastE allowed := by
  have ok := fun A ha ↦ c.permitted (V := Meter.flexDevices F cls (Varying.positive q) enc fill A pad)
    (pq.add (PolyBound.const 1)) pl (poly_height pq) (sizes_poly pm pq (poly_height pq))
    (Meter.work_poly pm pq (poly_height pq) pp) pu (valid A ha)
    (Meter.flexBounded cost (limits A ha))
  exact ⟨independent, uniformKey, lengths, nike, se, fun A ha ↦ (ok A ha).1,
    fun A ha ↦ (ok A ha).2⟩

theorem OneGames.of_required (C : Meter.Menus m q L)
    (valid : ∀ A, allowed A → cert _
      (Meter.installed (Meter.requiredPlans C) (Meter.requiredClassifiers C) (Varying.positive q) enc
        fill A pad)) :
    OneGames (Meter.requiredPlans C) S fill pad enc len fastH fastE allowed :=
  OneGames.of_meter independent uniformKey lengths nike se pm pq pl c pu limits
    (Meter.required_poly pm pq pl) (Meter.required_bounded C) valid

end DerivedOutput

end Proofs.BeeKEM.Security.Live.Wide.Select
