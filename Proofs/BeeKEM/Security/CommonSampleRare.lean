module

public import Proofs.BeeKEM.Security.CommonSampleOneKey

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Sample

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Nat → Suite} {bits : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
variable {m q h L M B u a w r : Nat → Nat} {hh : ∀ z, 0 < h z}
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit}

open Compile (Catalog Schedule)
open Residual
open Lottery (small_add)

variable {C : Catalog m q w} {use : Schedule m} {p : Rules m}
    {ε : Nat → ℝ≥0∞} {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (bits z)}

section OriginalOutput

variable {A : Actors P bits m}
    {len : ∀ z, (P z).SK → Nat}
    {fastH : Oracle.OneKey.Programs P (Raw.Random P (Plain.Tapes P bits m q h) bits h (sizes m q h)) → Prop}
    {fastE : Oracle.Single.Programs P (Raw.Random P (Plain.Tapes P bits m q h) bits h (sizes m q h)) → Prop}
    {fastO : _root_.Proofs.BeeKEM.Security.Wave.Observers P bits
      (Raw.PublicSide P (Plain.Tapes P bits m q h) bits h (sizes m q h)) → Prop}

theorem raw_rare (v : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pa : PolyBound a) (pos : ∀ z, 0 < a z) (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (limit : ∀ z, Game.QueryBound (A z) (q z + 1)) (room : ∀ z, Nat.clog 2 (q z + 2) < h z)
    (eligible : Eligible p) (reads : ∀ z k, 1 ≤ k → Public.Reads (accesses (use z k)) (A z))
    (rare : Rare C use p hh K e (fun _ ↦ Data.unchanged) S (fun z _ ↦ A z) a)
    (independent : ∀ z, (S z).root = ((S z).pairs.map Prod.fst).prod (S z).pairs)
    (lengths : ∀ z x y, len z x = len z y)
    (nike : Averaging.Secure (Oracle.OneKey.game (Raw.batch (Plain.inputs m q h S bits) bits h (sizes m q h) len))
      (fun a ↦ fastH a ∧ Oracle.OneKey.Allowed a))
    (se : Averaging.Secure (Oracle.Single.game (Raw.batch (Plain.inputs m q h S bits) bits h (sizes m q h) len))
      (fun a ↦ fastE a ∧ Oracle.Single.Allowed len a))
    (output : _root_.Proofs.BeeKEM.Security.Wave.OutputSecure (fun z ↦ (S z).root) e
      (fun z ↦ Raw.publicSide (Plain.inputs m q h S bits z) (bits z) (h z) (sizes m q h z)
        (Compile.Selected.count w (length a) q z)) fastO)
    (allowedH : fastH (Oracle.OneKey.programs
      (Direct.left (Compile.Selected.rawPlans C use (long pos) hh e fill pad A)) (sizes m q h)))
    (allowedE : fastE (Oracle.Single.programs
      (Direct.right (Compile.Selected.rawPlans C use (long pos) hh e fill pad A)) (sizes m q h)))
    (allowedO : fastO (Direct.terminal
      (Compile.Selected.rawPlans C use (long pos) hh e fill pad A)))
    (permittedH : fastH (Oracle.OneKey.programs
      (Direct.left (Compile.Selected.rawProbes C use p (long pos) hh e fill pad A)) (sizes m q h)))
    (permittedE : fastE (Oracle.Single.programs
      (Direct.right (Compile.Selected.rawProbes C use p (long pos) hh e fill pad A)) (sizes m q h)))
    (permittedO : fastO (Direct.terminal
      (Compile.Selected.rawProbes C use p (long pos) hh e fill pad A))) :
    UniformSmall (advantage m q h hh K e S A) ∧
      Reliable m q h hh K e S A := by
  have tiny := charge_small C use p hh K e (fun _ ↦ Data.unchanged) S (fun z _ ↦ A z)
    pos rare
  exact raw_one v pm pq ph (Lottery.Retry.length_poly pa) fixed small limit room eligible reads
    tiny independent lengths nike se output allowedH allowedE allowedO permittedH permittedE permittedO

end OriginalOutput

section DerivedOutput

variable {A : Derived.Actors P bits m q} {enc : ∀ z, (P z).DK → Bits (bits z)}
    {decode : ∀ z, Bits (bits z) → (P z).SK}
    {len : ∀ z, (P z).SK → Nat}
    {fastH : Oracle.OneKey.Programs P (Flex.Random P (Plain.Tapes P bits m q h) bits h (sizes m q h)) → Prop}
    {fastE : Oracle.Single.Programs P (Flex.Random P (Plain.Tapes P bits m q h) bits h (sizes m q h)) → Prop}

theorem flex_rare (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (v : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pa : PolyBound a) (pos : ∀ z, 0 < a z) (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (limit : ∀ z t, Game.QueryBound (A z t) (q z + 1)) (room : ∀ z, Nat.clog 2 (q z + 2) < h z)
    (eligible : Eligible p) (reads : ∀ z k, 1 ≤ k → ∀ t, Public.Reads (accesses (use z k)) (A z t))
    (uniformKey : ∀ z, MeasurePreserving (enc z) (S z).keys (uniform (bits z)))
    (rare : Rare C use p hh K e (fun z ↦ Derived.transform (enc z) (decode z)) S A a)
    (independent : ∀ z, (S z).root = ((S z).pairs.map Prod.fst).prod (S z).pairs)
    (lengths : ∀ z x y, len z x = len z y)
    (nike : Averaging.Secure (Oracle.OneKey.game (Flex.batch (Plain.inputs m q h S bits) bits h (sizes m q h) len))
      (fun a ↦ fastH a ∧ Oracle.OneKey.Allowed a))
    (se : Averaging.Secure (Oracle.Single.game (Flex.batch (Plain.inputs m q h S bits) bits h (sizes m q h) len))
      (fun a ↦ fastE a ∧ Oracle.Single.Allowed len a))
    (allowedH : fastH (Oracle.OneKey.programs
      (Flex.left (Compile.Selected.flexPlans C use (long pos) hh enc fill pad A)) (fun z ↦ sizes m q h z+1)))
    (allowedE : fastE (Oracle.Single.programs
      (Flex.right (Compile.Selected.flexPlans C use (long pos) hh enc fill pad A)) (sizes m q h)))
    (permittedH : fastH (Oracle.OneKey.programs
      (Flex.left (Compile.Selected.flexProbes C use p (long pos) hh enc fill pad A)) (fun z ↦ sizes m q h z+1)))
    (permittedE : fastE (Oracle.Single.programs
      (Flex.right (Compile.Selected.flexProbes C use p (long pos) hh enc fill pad A)) (sizes m q h))) :
    UniformSmall (Derived.advantage m q h hh K e S A enc decode) ∧
      Derived.Reliable m q h hh K e S A enc decode := by
  have tiny := charge_small C use p hh K e (fun z ↦ Derived.transform (enc z) (decode z)) S A
    pos rare
  exact flex_one parse v pm pq ph (Lottery.Retry.length_poly pa) fixed small limit room eligible reads
    uniformKey tiny independent lengths nike se allowedH allowedE permittedH permittedE

end DerivedOutput

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Sample
