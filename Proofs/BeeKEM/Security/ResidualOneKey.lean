module

public import Proofs.BeeKEM.Security.ResidualMain
public import Proofs.BeeKEM.Security.ResidualRequired
public import Proofs.BeeKEM.Security.OracleOneKeySelect
public import Proofs.BeeKEM.Security.SelectCostRequired

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Residual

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

def requiredRules (C : Meter.Menus m q L) : Rules m :=
  fun z k ↦ requiredScreen (C z k) k

variable {C : Meter.Menus m q L} {ε : Nat → ℝ≥0∞} {fill : ∀ z, (P z).SK}
    {pad : ∀ z, Bits (bits z)}

section OriginalOutput

variable {A : Actors P bits m}
    {len : ∀ z, (P z).SK → Nat}
    {fastH : Oracle.OneKey.Programs P (Raw.Random P (Plain.Tapes P bits m q h) bits h (sizes m q h)) → Prop}
    {fastE : Oracle.Single.Programs P (Raw.Random P (Plain.Tapes P bits m q h) bits h (sizes m q h)) → Prop}
    {fastO : _root_.Proofs.BeeKEM.Security.Wave.Observers P bits
      (Raw.PublicSide P (Plain.Tapes P bits m q h) bits h (sizes m q h)) → Prop}

theorem raw_required (v : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q)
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
    (allowedH : fastH (Oracle.OneKey.programs
      (RawGroups.left (rawPlans (Meter.requiredPlans C) (requiredRules C) hh e fill A pad)) (sizes m q h)))
    (allowedE : fastE (Oracle.Single.programs
      (RawGroups.right (rawPlans (Meter.requiredPlans C) (requiredRules C) hh e fill A pad)) (sizes m q h)))
    (allowedO : fastO (RawGroups.terminal
      (rawPlans (Meter.requiredPlans C) (requiredRules C) hh e fill A pad))) :
    (UniformSmall (advantage m q h hh K e S A) ↔
      UniformSmall (magnitude (rawPart q (requiredRules C) hh K e S A))) ∧ Reliable m q h hh K e S A := by
  let _ : ∀ z, Countable (Raw.Random P (Plain.Tapes P bits m q h) bits h (sizes m q h) z) :=
    fun _ ↦ raw_count
  let _ : ∀ z, MeasurableSingletonClass
      (Raw.Random P (Plain.Tapes P bits m q h) bits h (sizes m q h) z) :=
    fun _ ↦ raw_meas
  have done := raw_main (fastH := Oracle.OneKey.Permitted fastH)
    (fastE := Oracle.Single.Permitted fastE)
    v pm pq ph pl fixed small limit room
    (fun z k _ ↦ covered_required (hh z) (K z) (e z) Data.unchanged (C z k) k (S z)
      (fun _ ↦ A z) (fun _ ↦ limit z) (room z)) independent lengths
    (Oracle.OneKey.from_single _ (K := K) (fun z ↦ (v z).pair) nike) (Oracle.Single.from_single _ se) output
    (Oracle.OneKey.permitted (sizes_poly pm pq ph) (RawGroups.oneKey_fit _) allowedH)
    (Oracle.Single.permitted (sizes_poly pm pq ph) (RawGroups.single_fit _) allowedE) allowedO
  exact ⟨done.1.iff_small, done.2⟩

end OriginalOutput

section DerivedOutput

variable {A : Derived.Actors P bits m q} {enc : ∀ z, (P z).DK → Bits (bits z)}
    {decode : ∀ z, Bits (bits z) → (P z).SK}
    {len : ∀ z, (P z).SK → Nat}
    {fastH : Oracle.OneKey.Programs P (Flex.Random P (Plain.Tapes P bits m q h) bits h (sizes m q h)) → Prop}
    {fastE : Oracle.Single.Programs P (Flex.Random P (Plain.Tapes P bits m q h) bits h (sizes m q h)) → Prop}

theorem flex_required (parse : ∀ z, Function.LeftInverse (decode z) (e z))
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
    (allowedH : fastH (Oracle.OneKey.programs
      (FlexGroups.left (flexPlans (Meter.requiredPlans C) (requiredRules C) hh enc fill A pad)) (fun z ↦ sizes m q h z+1)))
    (allowedE : fastE (Oracle.Single.programs
      (FlexGroups.right (flexPlans (Meter.requiredPlans C) (requiredRules C) hh enc fill A pad)) (sizes m q h))) :
    (UniformSmall (Derived.advantage m q h hh K e S A enc decode) ↔
      UniformSmall (magnitude (flexPart (requiredRules C) hh K e S A enc decode))) ∧
      Derived.Reliable m q h hh K e S A enc decode := by
  let _ : ∀ z, Countable (Flex.Random P (Plain.Tapes P bits m q h) bits h (sizes m q h) z) :=
    fun _ ↦ flex_count
  let _ : ∀ z, MeasurableSingletonClass
      (Flex.Random P (Plain.Tapes P bits m q h) bits h (sizes m q h) z) :=
    fun _ ↦ flex_meas
  have done := flex_main (fastH := Oracle.OneKey.Permitted fastH)
    (fastE := Oracle.Single.Permitted fastE)
    parse v pm pq ph pl fixed small limit room
    (fun z k _ ↦ covered_required (hh z) (K z) (e z) (Derived.transform (enc z) (decode z))
      (C z k) k (S z) (A z) (limit z) (room z)) uniformKey independent lengths
    (Oracle.OneKey.from_single _ (K := K) (fun z ↦ (v z).pair) nike) (Oracle.Single.from_single _ se)
    (Oracle.OneKey.permitted ((sizes_poly pm pq ph).add (PolyBound.const 1))
      (FlexGroups.oneKey_fit _) allowedH)
    (Oracle.Single.permitted (sizes_poly pm pq ph) (FlexGroups.single_fit _) allowedE)
  exact ⟨done.1.iff_small, done.2⟩

end DerivedOutput

end Proofs.BeeKEM.Security.Live.Wide.Select.Residual
