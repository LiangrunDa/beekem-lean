module

public import Proofs.BeeKEM.Security.CoverFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Cover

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

open Residual (magnitude requiredRules)
open PastLog (shortfall)

variable {d : Nat → Nat} {T : Tables m q d L} {ε : Nat → ℝ≥0∞} {fill : ∀ z, (P z).SK}
    {pad : ∀ z, Bits (bits z)}

section OriginalOutput

variable {A : Actors P bits m}
    {len : ∀ z, (P z).SK → Nat}
    {fastH : Oracle.OneKey.Programs P (Raw.Random P (Plain.Tapes P bits m q h) bits h (sizes m q h)) → Prop}
    {fastE : Oracle.Single.Programs P (Raw.Random P (Plain.Tapes P bits m q h) bits h (sizes m q h)) → Prop}
    {fastO : _root_.Proofs.BeeKEM.Security.Wave.Observers P bits
      (Raw.PublicSide P (Plain.Tapes P bits m q h) bits h (sizes m q h)) → Prop}

theorem raw_iff (v : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pl : PolyBound L) (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (limit : ∀ z, Game.QueryBound (A z) (q z + 1))
    (room : ∀ z, Nat.clog 2 (q z + 2) < h z)
    (ok : Few (q := q) hh K e S (fun _ ↦ Data.unchanged) (fun z _ ↦ A z) d)
    (independent : ∀ z, (S z).root = ((S z).pairs.map Prod.fst).prod (S z).pairs)
    (lengths : ∀ z x y, len z x = len z y)
    (nike : Averaging.Secure (Oracle.OneKey.game (Raw.batch (Plain.inputs m q h S bits) bits h (sizes m q h) len))
      (fun a ↦ fastH a ∧ Oracle.OneKey.Allowed a))
    (se : Averaging.Secure (Oracle.Single.game (Raw.batch (Plain.inputs m q h S bits) bits h (sizes m q h) len))
      (fun a ↦ fastE a ∧ Oracle.Single.Allowed len a))
    (output : _root_.Proofs.BeeKEM.Security.Wave.OutputSecure (fun z ↦ (S z).root) e
      (fun z ↦ Raw.publicSide (Plain.inputs m q h S bits z) (bits z) (h z) (sizes m q h z)
        (budget q z * L z * budget q z)) fastO)
    (allowedH : fastH (Oracle.OneKey.programs
      (RawGroups.left (Residual.rawPlans (Meter.requiredPlans T.menus) (requiredRules T.menus) hh e fill A pad)) (sizes m q h)))
    (allowedE : fastE (Oracle.Single.programs
      (RawGroups.right (Residual.rawPlans (Meter.requiredPlans T.menus) (requiredRules T.menus) hh e fill A pad)) (sizes m q h)))
    (allowedO : fastO (RawGroups.terminal
      (Residual.rawPlans (Meter.requiredPlans T.menus) (requiredRules T.menus) hh e fill A pad))) :
    (UniformSmall (advantage m q h hh K e S A) ↔
      UniformSmall (magnitude (shortfall (q := q) hh K e S (fun _ ↦ Data.unchanged) (fun z _ ↦ A z)))) ∧ Reliable m q h hh K e S A := by
  have res := Residual.raw_required (C := T.menus) v pm pq ph pl fixed small limit room
    independent lengths nike se output allowedH allowedE allowedO
  exact ⟨res.1.trans (T.small_iff ok), res.2⟩

end OriginalOutput

section DerivedOutput

variable {A : Derived.Actors P bits m q} {enc : ∀ z, (P z).DK → Bits (bits z)}
    {decode : ∀ z, Bits (bits z) → (P z).SK}
    {len : ∀ z, (P z).SK → Nat}
    {fastH : Oracle.OneKey.Programs P (Flex.Random P (Plain.Tapes P bits m q h) bits h (sizes m q h)) → Prop}
    {fastE : Oracle.Single.Programs P (Flex.Random P (Plain.Tapes P bits m q h) bits h (sizes m q h)) → Prop}

theorem flex_iff (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (v : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pl : PolyBound L) (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (limit : ∀ z t, Game.QueryBound (A z t) (q z + 1))
    (room : ∀ z, Nat.clog 2 (q z + 2) < h z)
    (uniformKey : ∀ z, MeasurePreserving (enc z) (S z).keys (uniform (bits z)))
    (ok : Few hh K e S (fun z ↦ Derived.transform (enc z) (decode z)) A d)
    (independent : ∀ z, (S z).root = ((S z).pairs.map Prod.fst).prod (S z).pairs)
    (lengths : ∀ z x y, len z x = len z y)
    (nike : Averaging.Secure (Oracle.OneKey.game (Flex.batch (Plain.inputs m q h S bits) bits h (sizes m q h) len))
      (fun a ↦ fastH a ∧ Oracle.OneKey.Allowed a))
    (se : Averaging.Secure (Oracle.Single.game (Flex.batch (Plain.inputs m q h S bits) bits h (sizes m q h) len))
      (fun a ↦ fastE a ∧ Oracle.Single.Allowed len a))
    (allowedH : fastH (Oracle.OneKey.programs
      (FlexGroups.left (Residual.flexPlans (Meter.requiredPlans T.menus) (requiredRules T.menus) hh enc fill A pad)) (fun z ↦ sizes m q h z+1)))
    (allowedE : fastE (Oracle.Single.programs
      (FlexGroups.right (Residual.flexPlans (Meter.requiredPlans T.menus) (requiredRules T.menus) hh enc fill A pad)) (sizes m q h))) :
    (UniformSmall (Derived.advantage m q h hh K e S A enc decode) ↔
      UniformSmall (magnitude (shortfall hh K e S (fun z ↦ Derived.transform (enc z) (decode z)) A))) ∧
      Derived.Reliable m q h hh K e S A enc decode := by
  have res := Residual.flex_required (C := T.menus) parse v pm pq ph pl fixed small limit room
    uniformKey independent lengths nike se allowedH allowedE
  exact ⟨res.1.trans (T.small_iff ok), res.2⟩

end DerivedOutput

end Proofs.BeeKEM.Security.Live.Wide.Select.Cover
