module

public import Proofs.BeeKEM.Security.LiveGrowingRecoverReady
public import Proofs.BeeKEM.Security.SelectMain

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.Recovery.Indexed

open MeasureTheory IdealSecret Batch.Path Wide
open scoped ENNReal

abbrev requestsBound (m r : Nat → Nat) := fun z ↦ cost (m z) (r z) + 1
abbrev height (m r : Nat → Nat) := fun z ↦ Nat.clog 2 (requestsBound m r z + 2) + 1
abbrev positive (m r : Nat → Nat) : ∀ z, 0 < height m r z := fun _ ↦ Nat.succ_pos _

theorem room (m r : Nat → Nat) (z : Nat) : Nat.clog 2 (requestsBound m r z + 2) < height m r z :=
  Nat.lt_succ_self _

def plans (m r : Nat → Nat) : Select.Strategies (All.count m) (requestsBound m r) (fun _ ↦ 1) :=
  fun z _ ↦ plan (0 : All.People (m z)) (requestsBound m r z)

variable {m r : Nat → Nat}

theorem bounded (pm : PolyBound m) (pr : PolyBound r) : PolyBound (requestsBound m r) :=
  (cost_poly pm pr).add (PolyBound.const 1)

theorem height_poly (pm : PolyBound m) (pr : PolyBound r) : PolyBound (height m r) :=
  ((bounded pm pr).add (PolyBound.const 2)).clog_two.add (PolyBound.const 1)

abbrev Judges (P : Nat → Suite) (bits m : Nat → Nat) :=
  ∀ z, Live.Wave.Round.Judge (All.People (m z)) (P z) (bits z)

abbrev TaggedJudges (P : Nat → Suite) (bits m r : Nat → Nat) :=
  ∀ z, (Wide.Slot (requestsBound m r z) → (P z).PK) →
    Live.Wave.Round.Judge (All.People (m z)) (P z) (bits z)

variable {P : Nat → Suite} {bits : Nat → Nat}

def actors (r : Nat → Nat) (guess : Judges P bits m) : Actors P bits (All.count m) :=
  fun z ↦ player 0 (All.second (m z)) (All.guests (m z)) (r z) (guess z)

def tagged (guess : TaggedJudges P bits m r) : Derived.Actors P bits (All.count m) (requestsBound m r) :=
  fun z t ↦ player 0 (All.second (m z)) (All.guests (m z)) (r z) (guess z t)

theorem queries (r : Nat → Nat) (guess : Judges P bits m) (z : Nat) :
    Game.QueryBound (actors r guess z) (requestsBound m r z + 1) := by
  simpa only [All.size, actors] using bound 0 (All.second (m z)) (All.guests (m z)) (r z) (guess z)

theorem tag_queries (guess : TaggedJudges P bits m r) (z : Nat)
    (t : Wide.Slot (requestsBound m r z) → (P z).PK) :
    Game.QueryBound (tagged guess z t) (requestsBound m r z + 1) := by
  simpa only [All.size, tagged] using bound 0 (All.second (m z)) (All.guests (m z)) (r z) (guess z t)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (S : ∀ z, Sources (P z) Unit)

theorem original_scope (r : Nat → Nat) (guess : Judges P bits m) (z k : Nat) :
    Select.Original (plans m r z k) (positive m r z) (K z) (e z) (S z) (actors r guess z) k :=
  Recovery.original_scope _ _ _ k (r z) (guess z) (All.distinct (m z)) (room m r z)
    (by rw [All.size]) (S z)

theorem tagged_scope (f : ∀ z, Transform (Draw (P z) (All.count m z) (requestsBound m r z)
    (height m r z)) (bits z)) (guess : TaggedJudges P bits m r) (z k : Nat) :
    Select.Scope (plans m r z k) (positive m r z) (K z) (e z) (f z) (S z) (tagged guess z) k :=
  Recovery.scope _ _ _ (f z) k (r z) (All.distinct (m z)) (room m r z)
    (by rw [All.size]) (S z) (guess z)

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
    {ε : Nat → ℝ≥0∞} {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (bits z)}
    {len : ∀ z, (P z).SK → Nat} {K e S}

local notation "M" => All.count m
local notation "Q" => requestsBound m r
local notation "H" => height m r
local notation "hh" => positive m r

abbrev RawRandom (P : Nat → Suite) (bits m r : Nat → Nat) :=
  Raw.Random P (Plain.Tapes P bits (All.count m) (requestsBound m r) (height m r))
    bits (height m r) (sizes (All.count m) (requestsBound m r) (height m r))

abbrev RawSide (P : Nat → Suite) (bits m r : Nat → Nat) :=
  Raw.PublicSide P (Plain.Tapes P bits (All.count m) (requestsBound m r) (height m r))
    bits (height m r) (sizes (All.count m) (requestsBound m r) (height m r))

abbrev FlexRandom (P : Nat → Suite) (bits m r : Nat → Nat) :=
  Flex.Random P (Plain.Tapes P bits (All.count m) (requestsBound m r) (height m r))
    bits (height m r) (sizes (All.count m) (requestsBound m r) (height m r))

section OriginalOutput

variable {fastH : Batch.NikePrograms P (RawRandom P bits m r) → Prop}
    {fastE : Batch.SePrograms P (RawRandom P bits m r) → Prop}
    {fastO : _root_.Proofs.BeeKEM.Security.Wave.Observers P bits (RawSide P bits m r) → Prop}

theorem original (guess : Judges P bits m)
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
        (Wide.budget Q z * 1 * Wide.budget Q z)) fastO)
    (allowedH : fastH (Select.RawGroups.left (Select.rawPlans (plans m r) hh e fill (actors r guess) pad)))
    (allowedE : fastE (Select.RawGroups.right (Select.rawPlans (plans m r) hh e fill (actors r guess) pad)))
    (allowedO : fastO (Select.RawGroups.terminal (Select.rawPlans (plans m r) hh e fill (actors r guess) pad))) :
    UniformSmall (advantage M Q H hh K e S (actors r guess)) ∧
      Reliable M Q H hh K e S (actors r guess) :=
  Select.raw_main v (pm.add (PolyBound.const 1)) (bounded pm pr) (height_poly pm pr)
    (PolyBound.const 1) fixed small (queries r guess) (room m r)
    (fun z k _ ↦ original_scope K e S r guess z k) independent lengths
    nike se output allowedH allowedE allowedO

end OriginalOutput

section DerivedOutput

variable {fastH : Batch.NikePrograms P (FlexRandom P bits m r) → Prop}
    {fastE : Batch.SePrograms P (FlexRandom P bits m r) → Prop}
    {enc : ∀ z, (P z).DK → Bits (bits z)} {decode : ∀ z, Bits (bits z) → (P z).SK}

theorem derived (guess : TaggedJudges P bits m r)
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
    (allowedH : fastH (Select.FlexGroups.left (Select.flexPlans (plans m r) hh enc fill (tagged guess) pad)))
    (allowedE : fastE (Select.FlexGroups.right (Select.flexPlans (plans m r) hh enc fill (tagged guess) pad))) :
    UniformSmall (Derived.advantage M Q H hh K e S (tagged guess) enc decode) ∧
      Derived.Reliable M Q H hh K e S (tagged guess) enc decode :=
  Select.flex_main parse v (pm.add (PolyBound.const 1)) (bounded pm pr) (height_poly pm pr)
    (PolyBound.const 1) fixed small (tag_queries guess) (room m r)
    (fun z k _ ↦ tagged_scope K e S (fun j ↦ Derived.transform (enc j) (decode j)) guess z k)
    uniformKey independent lengths nike se allowedH allowedE

end DerivedOutput

end Proofs.BeeKEM.Security.Live.Growing.Recovery.Indexed
