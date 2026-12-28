module

public import Proofs.BeeKEM.Security.SelectCostResidualProgram

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Meter

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Nat → Suite} {bits : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
variable {m q h L : Nat → Nat} {hh : ∀ z, 0 < h z}
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit}

open Residual (requiredRules magnitude rawPart flexPart)

variable {C : Menus m q L} {unit : Nat → Nat} {ε : Nat → ℝ≥0∞} {fill : ∀ z, (P z).SK}
    {pad : ∀ z, Bits (bits z)}

section OriginalOutput

variable {A : Actors P bits m} {allowed : Actors P bits m → Prop}
    {cert : RawGroups.Certificate P (Plain.Tapes P bits m q h) bits h (sizes m q h) (budget q) L}
    {len : ∀ z, (P z).SK → Nat}
    {fastH : Oracle.OneKey.Programs P (Raw.Random P (Plain.Tapes P bits m q h) bits h (sizes m q h)) → Prop}
    {fastE : Oracle.Single.Programs P (Raw.Random P (Plain.Tapes P bits m q h) bits h (sizes m q h)) → Prop}
    {fastO : _root_.Proofs.BeeKEM.Security.Wave.Observers P bits
      (Raw.PublicSide P (Plain.Tapes P bits m q h) bits h (sizes m q h)) → Prop}

theorem raw_residual (v : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pl : PolyBound L) (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (limit : ∀ z, Game.QueryBound (A z) (q z + 1))
    (room : ∀ z, Nat.clog 2 (q z + 2) < h z)
    (independent : ∀ z, (S z).root = ((S z).pairs.map Prod.fst).prod (S z).pairs)
    (lengths : ∀ z x y, len z x = len z y)
    (nike : Averaging.Secure (Oracle.OneKey.game (Raw.batch (Plain.inputs m q h S bits) bits h (sizes m q h) len))
      (fun a ↦ fastH a ∧ Oracle.OneKey.Allowed a))
    (se : Averaging.Secure (Oracle.Single.game (Raw.batch (Plain.inputs m q h S bits) bits h (sizes m q h) len))
      (fun a ↦ fastE a ∧ Oracle.Single.Allowed len a))
    (output : _root_.Proofs.BeeKEM.Security.Wave.OutputSecure (fun z ↦ (S z).root) e
      (fun z ↦ Raw.publicSide (Plain.inputs m q h S bits z) (bits z) (h z) (sizes m q h z)
        (budget q z * L z * budget q z)) fastO)
    (c : RawGroups.OneCovers cert unit fastH fastE fastO) (pu : PolyBound unit)
    (valid : ∀ B, allowed B → (∀ z, Game.QueryBound (B z) (q z+1)) →
      cert _ (residualRawDevices C hh e fill B pad))
    (admitted : allowed A) :
    (UniformSmall (advantage m q h hh K e S A) ↔
      UniformSmall (magnitude (rawPart q (requiredRules C) hh K e S A))) ∧ Reliable m q h hh K e S A := by
  obtain ⟨a, b, o⟩ := c.permitted (V := residualRawDevices C hh e fill A pad)
    (pq.add (PolyBound.const 1)) pl ph (sizes_poly pm pq ph)
    (residualWork_poly pm pq ph pl) pu (valid A admitted limit) (residualRawBounded limit)
  exact Residual.raw_required v pm pq ph pl fixed small limit room independent lengths
    nike se output a b o

end OriginalOutput

section DerivedOutput

variable {A : Derived.Actors P bits m q} {allowed : Derived.Actors P bits m q → Prop}
    {cert : Flex.Machine.Certificate P (Plain.Tapes P bits m q h) bits h (sizes m q h)
      (groupedCount (budget q) L)}
    {enc : ∀ z, (P z).DK → Bits (bits z)}
    {decode : ∀ z, Bits (bits z) → (P z).SK}
    {len : ∀ z, (P z).SK → Nat}
    {fastH : Oracle.OneKey.Programs P (Flex.Random P (Plain.Tapes P bits m q h) bits h (sizes m q h)) → Prop}
    {fastE : Oracle.Single.Programs P (Flex.Random P (Plain.Tapes P bits m q h) bits h (sizes m q h)) → Prop}

theorem flex_residual (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (v : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pl : PolyBound L) (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (limit : ∀ z t, Game.QueryBound (A z t) (q z + 1))
    (room : ∀ z, Nat.clog 2 (q z + 2) < h z)
    (uniformKey : ∀ z, MeasurePreserving (enc z) (S z).keys (uniform (bits z)))
    (independent : ∀ z, (S z).root = ((S z).pairs.map Prod.fst).prod (S z).pairs)
    (lengths : ∀ z x y, len z x = len z y)
    (nike : Averaging.Secure (Oracle.OneKey.game (Flex.batch (Plain.inputs m q h S bits) bits h (sizes m q h) len))
      (fun a ↦ fastH a ∧ Oracle.OneKey.Allowed a))
    (se : Averaging.Secure (Oracle.Single.game (Flex.batch (Plain.inputs m q h S bits) bits h (sizes m q h) len))
      (fun a ↦ fastE a ∧ Oracle.Single.Allowed len a))
    (c : FlexGroups.OneCovers cert unit fastH fastE) (pu : PolyBound unit)
    (valid : ∀ B, allowed B → (∀ z t, Game.QueryBound (B z t) (q z+1)) →
      cert _ (residualInstalled C hh enc fill B pad))
    (admitted : allowed A) :
    (UniformSmall (Derived.advantage m q h hh K e S A enc decode) ↔
      UniformSmall (magnitude (flexPart (requiredRules C) hh K e S A enc decode))) ∧
      Derived.Reliable m q h hh K e S A enc decode := by
  obtain ⟨a, b⟩ := c.permitted (V := residualFlexDevices C hh enc fill A pad)
    (pq.add (PolyBound.const 1)) pl ph (sizes_poly pm pq ph)
    (residualWork_poly pm pq ph pl) pu (valid A admitted limit) (residualFlexBounded limit)
  exact Residual.flex_required parse v pm pq ph pl fixed small limit room uniformKey
    independent lengths nike se a b

end DerivedOutput

end Proofs.BeeKEM.Security.Live.Wide.Select.Meter
