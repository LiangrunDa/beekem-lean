module

public import Proofs.BeeKEM.Security.SelectPartitionPrograms
public import Proofs.BeeKEM.Security.SelectCostFamily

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

variable {F : Strategies m q L} {ε : Nat → ℝ≥0∞} {fill : ∀ z, (P z).SK}
    {pad : ∀ z, Bits (bits z)} {unit p : Nat → Nat} {cls : Classifiers F}

variable {len : ∀ z, (P z).SK → Nat}

section OriginalOutput

open Raw.Machine (KeyFamily EncFamily OutFamily)

variable {A : Actors P bits m}
    {permitH : KeyFamily P (Plain.Tapes P bits m q h) bits h (sizes m q h) → Prop}
    {permitE : EncFamily P (Plain.Tapes P bits m q h) bits h (sizes m q h) → Prop}
    {permitO : OutFamily P (Plain.Tapes P bits m q h) bits h (sizes m q h) → Prop}

theorem raw_of_programs (v : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pl : PolyBound L) (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (limit : ∀ z, Game.QueryBound (A z) (q z + 1))
    (room : ∀ z, Nat.clog 2 (q z + 2) < h z)
    (scope : ∀ z k, 1 ≤ k → Original (F z k) (hh z) (K z) (e z) (S z) (A z) k)
    (independent : ∀ z, (S z).root = ((S z).pairs.map Prod.fst).prod (S z).pairs)
    (lengths : ∀ z x y, len z x = len z y)
    (pu : PolyBound unit) (pp : PolyBound p) (cost : Bounded cls p)
    (sec : RawGroups.SecurePrograms (Plain.inputs m q h S bits) h (sizes m q h)
      (groupedCount (budget q) L) unit len e permitH permitE permitO)
    (a : permitH (RawGroups.keyCode (rawDevices F cls hh e fill A pad)))
    (b : permitE (RawGroups.encCode (rawDevices F cls hh e fill A pad)))
    (c : permitO (RawGroups.outCode (rawDevices F cls hh e fill A pad))) :
    UniformSmall (advantage m q h hh K e S A) ∧ Reliable m q h hh K e S A := by
  refine raw_of_tests v pm pq ph pl fixed small limit room scope
    (RawGroups.of_programs (rawDevices F cls hh e fill A pad) (Plain.inputs m q h S bits)
      ph (sizes_poly pm pq ph) (work_poly pm pq ph pp) pu (rawBounded cost limit)
      lengths independent ?_ ?_ sec a b c)
  · exact fun z k _ ↦ aligned (F z k) (hh z) (e z) (fill z) k (A z) (pad z)
  · exact fun _ _ _ _ _ _ _ ↦ rfl

end OriginalOutput

section DerivedOutput

open FlexGroups (KeyFamily EncFamily)

variable {A : Derived.Actors P bits m q} {enc : ∀ z, (P z).DK → Bits (bits z)}
    {decode : ∀ z, Bits (bits z) → (P z).SK}
    {permitH : KeyFamily P (Plain.Tapes P bits m q h) bits h (sizes m q h) → Prop}
    {permitE : EncFamily P (Plain.Tapes P bits m q h) bits h (sizes m q h) → Prop}

theorem flex_of_programs (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (v : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pl : PolyBound L) (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (limit : ∀ z t, Game.QueryBound (A z t) (q z + 1))
    (room : ∀ z, Nat.clog 2 (q z + 2) < h z)
    (scope : ∀ z k, 1 ≤ k →
      Scope (F z k) (hh z) (K z) (e z) (Derived.transform (enc z) (decode z)) (S z) (A z) k)
    (uniformKey : ∀ z, MeasurePreserving (enc z) (S z).keys (uniform (bits z)))
    (independent : ∀ z, (S z).root = ((S z).pairs.map Prod.fst).prod (S z).pairs)
    (lengths : ∀ z x y, len z x = len z y)
    (pu : PolyBound unit) (pp : PolyBound p) (cost : Bounded cls p)
    (sec : FlexGroups.SecurePrograms (Plain.inputs m q h S bits) h (sizes m q h)
      (groupedCount (budget q) L) unit len permitH permitE)
    (a : permitH (FlexGroups.keyCode (flexDevices F cls hh enc fill A pad)))
    (b : permitE (FlexGroups.encCode (flexDevices F cls hh enc fill A pad))) :
    UniformSmall (Derived.advantage m q h hh K e S A enc decode) ∧
      Derived.Reliable m q h hh K e S A enc decode :=
  flex_of_tests parse v pm pq ph pl fixed small limit room scope uniformKey
    (FlexGroups.of_programs (flexDevices F cls hh enc fill A pad) (Plain.inputs m q h S bits)
      ph (sizes_poly pm pq ph) (work_poly pm pq ph pp) pu (flexBounded cost limit)
      lengths independent sec a b)

end DerivedOutput

end Proofs.BeeKEM.Security.Live.Wide.Select.Meter
