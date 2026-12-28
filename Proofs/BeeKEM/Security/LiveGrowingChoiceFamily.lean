module

public import Proofs.BeeKEM.Security.LiveGrowingChoiceBound

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.Recovery.Choice

open MeasureTheory IdealSecret Batch.Path Wide Recovery.Indexed
open scoped ENNReal

variable {P : Nat → Suite} {bits m r : Nat → Nat}

def grid (m r : Nat → Nat) : Select.Sparse.Schedules (All.count m) (requestsBound m r)
    (fun _ ↦ 2) (fun _ ↦ 2) (fun z ↦ (All.guests (m z)).length+5) where
  plans z _ := scheme 0 (All.second (m z)) (requestsBound m r z)
  rows z _ := schedule 0 (All.second (m z)) _ (Four.capacity m r z)

abbrev Picks (P : Nat → Suite) (m : Nat → Nat) :=
  ∀ z, Decide (All.People (m z)) (P z)

abbrev Guesses (P : Nat → Suite) (bits m : Nat → Nat) :=
  ∀ z, Judges (All.People (m z)) (P z) (bits z)

abbrev TaggedPicks (P : Nat → Suite) (m r : Nat → Nat) :=
  ∀ z, (Wide.Slot (requestsBound m r z) → (P z).PK) → Decide (All.People (m z)) (P z)

abbrev TaggedGuesses (P : Nat → Suite) (bits m r : Nat → Nat) :=
  ∀ z, (Wide.Slot (requestsBound m r z) → (P z).PK) → Judges (All.People (m z)) (P z) (bits z)

def actors (r : Nat → Nat) (pick : Picks P m) (guess : Guesses P bits m) :
    Actors P bits (All.count m) :=
  fun z ↦ player 0 (All.second (m z)) (All.guests (m z)) (r z) (pick z) (guess z)

def tagged (pick : TaggedPicks P m r) (guess : TaggedGuesses P bits m r) :
    Derived.Actors P bits (All.count m) (requestsBound m r) :=
  fun z t ↦ player 0 (All.second (m z)) (All.guests (m z)) (r z) (pick z t) (guess z t)

theorem queries (r : Nat → Nat) (pick : Picks P m) (guess : Guesses P bits m) (z : Nat) :
    Game.QueryBound (actors r pick guess z) (requestsBound m r z+1) :=
  (bound 0 (All.second (m z)) (All.guests (m z)) (r z) (pick z) (guess z)).mono
    (Nat.succ_le_succ (Four.capacity m r z))

theorem tag_queries (pick : TaggedPicks P m r) (guess : TaggedGuesses P bits m r)
    (z : Nat) (t : Wide.Slot (requestsBound m r z) → (P z).PK) :
    Game.QueryBound (tagged pick guess z t) (requestsBound m r z+1) :=
  (bound 0 (All.second (m z)) (All.guests (m z)) (r z) (pick z t) (guess z t)).mono
    (Nat.succ_le_succ (Four.capacity m r z))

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

theorem original_family (pick : Picks P m) (guess : Guesses P bits m)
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
        8) fastO)
    (allowedH : fastH (Select.RawGroups.left (Select.Sparse.rawPlans (grid m r) hh e fill (actors r pick guess) pad)))
    (allowedE : fastE (Select.RawGroups.right (Select.Sparse.rawPlans (grid m r) hh e fill (actors r pick guess) pad)))
    (allowedO : fastO (Select.RawGroups.terminal (Select.Sparse.rawPlans (grid m r) hh e fill (actors r pick guess) pad))) :
    UniformSmall (advantage M Q H hh K e S (actors r pick guess)) ∧
      Reliable M Q H hh K e S (actors r pick guess) :=
  Select.Sparse.raw_main v (pm.add (PolyBound.const 1)) (bounded pm pr) (height_poly pm pr)
    (PolyBound.const 2) (PolyBound.const 2) fixed small (queries r pick guess) (room m r)
    (fun z k _ ↦ Choice.original_scope (hh z) (K z) (e z) k (All.distinct (m z))
      (room m r z) (Four.capacity m r z) (S z) (pick z) (guess z))
    (fun z k _ ↦ ((grid m r).rows z k).targets.scores _ _ _ _ (fun _ ↦
      possible k (All.distinct (m z)) (Four.capacity m r z) (pick z) (guess z))) independent lengths
    nike se output allowedH allowedE allowedO

end OriginalOutput

section DerivedOutput

variable {fastH : Batch.NikePrograms P (FlexRandom P bits m r) → Prop}
    {fastE : Batch.SePrograms P (FlexRandom P bits m r) → Prop}
    {enc : ∀ z, (P z).DK → Bits (bits z)} {decode : ∀ z, Bits (bits z) → (P z).SK}

theorem derived_family (pick : TaggedPicks P m r) (guess : TaggedGuesses P bits m r)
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
    (allowedH : fastH (Select.FlexGroups.left (Select.Sparse.flexPlans (grid m r) hh enc fill (tagged pick guess) pad)))
    (allowedE : fastE (Select.FlexGroups.right (Select.Sparse.flexPlans (grid m r) hh enc fill (tagged pick guess) pad))) :
    UniformSmall (Derived.advantage M Q H hh K e S (tagged pick guess) enc decode) ∧
      Derived.Reliable M Q H hh K e S (tagged pick guess) enc decode :=
  Select.Sparse.flex_main parse v (pm.add (PolyBound.const 1)) (bounded pm pr) (height_poly pm pr)
    (PolyBound.const 2) (PolyBound.const 2) fixed small (tag_queries pick guess) (room m r)
    (fun z k _ ↦ Choice.scope (hh z) (K z) (e z) k (All.distinct (m z))
      (room m r z) (Four.capacity m r z) (S z) _ (pick z) (guess z))
    (fun z k _ ↦ ((grid m r).rows z k).targets.scores _ _ _ _ (fun x ↦
      possible k (All.distinct (m z)) (Four.capacity m r z) (pick z (Derived.tags x)) (guess z (Derived.tags x))))
    uniformKey independent lengths nike se allowedH allowedE

end DerivedOutput

end Proofs.BeeKEM.Security.Live.Growing.Recovery.Choice
