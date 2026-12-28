module

public import Proofs.BeeKEM.Security.LiveSparseMain
public import Proofs.BeeKEM.Security.LiveGrowingSparseBound

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.Recovery.Four

open MeasureTheory IdealSecret Batch.Path Wide Recovery.Indexed
open scoped ENNReal

variable {P : Nat → Suite} {bits m r : Nat → Nat}

theorem capacity (m r : Nat → Nat) (z : Nat) :
    cost (All.guests (m z)).length (r z) + 1 ≤ requestsBound m r z := by rw [All.size]

def grid (m r : Nat → Nat) : Select.Sparse.Schedules (All.count m) (requestsBound m r)
    (fun _ ↦ 1) (fun _ ↦ 2) (fun z ↦ (All.guests (m z)).length+5) where
  plans z _ := scheme (0 : All.People (m z)) (requestsBound m r z)
  rows z _ := schedule 0 _ (capacity m r z)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit}

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
    {ε : Nat → ℝ≥0∞} {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (bits z)}
    {len : ∀ z, (P z).SK → Nat}

local notation "M" => All.count m
local notation "Q" => requestsBound m r
local notation "H" => height m r
local notation "hh" => positive m r

section OriginalOutput

variable {fastH : Batch.NikePrograms P (RawRandom P bits m r) → Prop}
    {fastE : Batch.SePrograms P (RawRandom P bits m r) → Prop}
    {fastO : _root_.Proofs.BeeKEM.Security.Wave.Observers P bits (RawSide P bits m r) → Prop}

theorem original_family (guess : Judges P bits m)
    (v : Dual.Consistent K S) (pm : PolyBound m) (pr : PolyBound r)
    (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (independent : ∀ z, (S z).root = ((S z).pairs.map Prod.fst).prod (S z).pairs)
    (lengths : ∀ z x y, len z x = len z y)
    (nike : Averaging.Secure (Raw.batch (Plain.inputs M Q H S bits) bits H (sizes M Q H) len).nikeGame
      (fun a ↦ fastH a ∧ Batch.HKR.Admissible a))
    (se : Averaging.Secure (Raw.batch (Plain.inputs M Q H S bits) bits H (sizes M Q H) len).encryptionGame
      (fun a ↦ fastE a ∧ Batch.CPA.Admissible len a))
    (output : _root_.Proofs.BeeKEM.Security.Wave.OutputSecure (fun z ↦ (S z).root) e
      (fun z ↦ Raw.publicSide (Plain.inputs M Q H S bits z) (bits z) (H z) (sizes M Q H z)
        4) fastO)
    (allowedH : fastH (Select.RawGroups.left (Select.Sparse.rawPlans (grid m r) hh e fill (actors r guess) pad)))
    (allowedE : fastE (Select.RawGroups.right (Select.Sparse.rawPlans (grid m r) hh e fill (actors r guess) pad)))
    (allowedO : fastO (Select.RawGroups.terminal (Select.Sparse.rawPlans (grid m r) hh e fill (actors r guess) pad))) :
    UniformSmall (advantage M Q H hh K e S (actors r guess)) ∧
      Reliable M Q H hh K e S (actors r guess) :=
  Select.Sparse.raw_main v (pm.add (PolyBound.const 1)) (bounded pm pr) (height_poly pm pr)
    (PolyBound.const 1) (PolyBound.const 2) fixed small (queries r guess) (room m r)
    (fun z k _ ↦ Four.original_scope (hh z) (K z) (e z) k (All.distinct (m z))
      (room m r z) (capacity m r z) (S z) (guess z))
    (fun z k _ ↦ ((grid m r).rows z k).targets.scores _ _ _ _ (fun _ ↦
      possible k (All.distinct (m z)) (capacity m r z) (guess z))) independent lengths
    nike se output allowedH allowedE allowedO

end OriginalOutput

section DerivedOutput

variable {fastH : Batch.NikePrograms P (FlexRandom P bits m r) → Prop}
    {fastE : Batch.SePrograms P (FlexRandom P bits m r) → Prop}
    {enc : ∀ z, (P z).DK → Bits (bits z)} {decode : ∀ z, Bits (bits z) → (P z).SK}

theorem derived_family (guess : TaggedJudges P bits m r)
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (v : Dual.Consistent K S) (pm : PolyBound m) (pr : PolyBound r)
    (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (uniformKey : ∀ z, MeasurePreserving (enc z) (S z).keys (uniform (bits z)))
    (independent : ∀ z, (S z).root = ((S z).pairs.map Prod.fst).prod (S z).pairs)
    (lengths : ∀ z x y, len z x = len z y)
    (nike : Averaging.Secure (Flex.batch (Plain.inputs M Q H S bits) bits H (sizes M Q H) len).nikeGame
      (fun a ↦ fastH a ∧ Batch.HKR.Admissible a))
    (se : Averaging.Secure (Flex.batch (Plain.inputs M Q H S bits) bits H (sizes M Q H) len).encryptionGame
      (fun a ↦ fastE a ∧ Batch.CPA.Admissible len a))
    (allowedH : fastH (Select.FlexGroups.left (Select.Sparse.flexPlans (grid m r) hh enc fill (tagged guess) pad)))
    (allowedE : fastE (Select.FlexGroups.right (Select.Sparse.flexPlans (grid m r) hh enc fill (tagged guess) pad))) :
    UniformSmall (Derived.advantage M Q H hh K e S (tagged guess) enc decode) ∧
      Derived.Reliable M Q H hh K e S (tagged guess) enc decode :=
  Select.Sparse.flex_main parse v (pm.add (PolyBound.const 1)) (bounded pm pr) (height_poly pm pr)
    (PolyBound.const 1) (PolyBound.const 2) fixed small (tag_queries guess) (room m r)
    (fun z k _ ↦ Four.scope (hh z) (K z) (e z) k (All.distinct (m z))
      (room m r z) (capacity m r z) (S z) _ (guess z))
    (fun z k _ ↦ ((grid m r).rows z k).targets.scores _ _ _ _ (fun x ↦
      possible k (All.distinct (m z)) (capacity m r z) (guess z (Derived.tags x))))
    uniformKey independent lengths nike se allowedH allowedE

end DerivedOutput

end Proofs.BeeKEM.Security.Live.Growing.Recovery.Four
