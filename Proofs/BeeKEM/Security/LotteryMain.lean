module

public import Proofs.BeeKEM.Security.LotteryFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Lottery

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Nat → Suite} {bits : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
variable {m q h L M B : Nat → Nat} {hh : ∀ z, 0 < h z}
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit}

open Residual

variable {J : Strategies m q L M} {ε : Nat → ℝ≥0∞} {fill : ∀ z, (P z).SK}
    {pad : ∀ z, Bits (bits z)}

section OriginalOutput

variable {A : Actors P bits m}
    {len : ∀ z, (P z).SK → Nat}
    {fastH : Batch.NikePrograms P (Raw.Random P (Plain.Tapes P bits m q h) bits h (sizes m q h)) → Prop}
    {fastE : Batch.SePrograms P (Raw.Random P (Plain.Tapes P bits m q h) bits h (sizes m q h)) → Prop}
    {fastO : _root_.Proofs.BeeKEM.Security.Wave.Observers P bits
      (Raw.PublicSide P (Plain.Tapes P bits m q h) bits h (sizes m q h)) → Prop}

theorem raw_main (v : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pb : PolyBound B) (positive : ∀ z, 0 < M z)
    (size : ∀ z, L z = M z * B z) (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (limit : ∀ z, Game.QueryBound (A z) (q z + 1))
    (room : ∀ z, Nat.clog 2 (q z + 2) < h z)
    (scope : ∀ z k, 1 ≤ k →
      Covered (J z k) (hh z) (K z) (e z) Data.unchanged (S z) (fun _ ↦ A z))
    (independent : ∀ z, (S z).root = ((S z).pairs.map Prod.fst).prod (S z).pairs)
    (lengths : ∀ z x y, len z x = len z y)
    (nike : Averaging.Secure (Raw.batch (Plain.inputs m q h S bits) bits h (sizes m q h) len).nikeGame
      (fun a ↦ fastH a ∧ Batch.HKR.Admissible a))
    (se : Averaging.Secure (Raw.batch (Plain.inputs m q h S bits) bits h (sizes m q h) len).encryptionGame
      (fun a ↦ fastE a ∧ Batch.CPA.Admissible len a))
    (output : _root_.Proofs.BeeKEM.Security.Wave.OutputSecure (fun z ↦ (S z).root) e
      (fun z ↦ Raw.publicSide (Plain.inputs m q h S bits z) (bits z) (h z) (sizes m q h z)
        (budget q z * L z * budget q z)) fastO)
    (allowedH : fastH (RawGroups.left (rawPlans J hh e fill A pad)))
    (allowedE : fastE (RawGroups.right (rawPlans J hh e fill A pad)))
    (allowedO : fastO (RawGroups.terminal (rawPlans J hh e fill A pad))) :
    Close (rawTotal m q h hh K e S A) (rawPart q (rules J) hh K e S A) ∧ Reliable m q h hh K e S A := by
  have tests := RawGroups.of_secure (rawPlans J hh e fill A pad) (Plain.inputs m q h S bits)
    (sizes_poly pm pq ph) lengths independent
    (fun z k _ i r ↦ aligned (plan (J z k) r) (hh z)
      (e z) (fill z) k (A z) (pad z) i 1)
    (fun _ _ _ _ _ _ _ ↦ rfl) nike se output allowedH allowedE allowedO
  exact raw_of_tests v pm pq ph pb positive size fixed small limit room scope tests

end OriginalOutput

section DerivedOutput

variable {A : Derived.Actors P bits m q} {enc : ∀ z, (P z).DK → Bits (bits z)}
    {decode : ∀ z, Bits (bits z) → (P z).SK}
    {len : ∀ z, (P z).SK → Nat}
    {fastH : Batch.NikePrograms P (Flex.Random P (Plain.Tapes P bits m q h) bits h (sizes m q h)) → Prop}
    {fastE : Batch.SePrograms P (Flex.Random P (Plain.Tapes P bits m q h) bits h (sizes m q h)) → Prop}

theorem flex_main (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (v : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pb : PolyBound B) (positive : ∀ z, 0 < M z)
    (size : ∀ z, L z = M z * B z) (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (limit : ∀ z t, Game.QueryBound (A z t) (q z + 1))
    (room : ∀ z, Nat.clog 2 (q z + 2) < h z)
    (scope : ∀ z k, 1 ≤ k →
      Covered (J z k) (hh z) (K z) (e z) (Derived.transform (enc z) (decode z)) (S z) (A z))
    (uniformKey : ∀ z, MeasurePreserving (enc z) (S z).keys (uniform (bits z)))
    (independent : ∀ z, (S z).root = ((S z).pairs.map Prod.fst).prod (S z).pairs)
    (lengths : ∀ z x y, len z x = len z y)
    (nike : Averaging.Secure (Flex.batch (Plain.inputs m q h S bits) bits h (sizes m q h) len).nikeGame
      (fun a ↦ fastH a ∧ Batch.HKR.Admissible a))
    (se : Averaging.Secure (Flex.batch (Plain.inputs m q h S bits) bits h (sizes m q h) len).encryptionGame
      (fun a ↦ fastE a ∧ Batch.CPA.Admissible len a))
    (allowedH : fastH (FlexGroups.left (flexPlans J hh enc fill A pad)))
    (allowedE : fastE (FlexGroups.right (flexPlans J hh enc fill A pad))) :
    Close (flexTotal hh K e S A enc decode) (flexPart (rules J) hh K e S A enc decode) ∧
      Derived.Reliable m q h hh K e S A enc decode := by
  have tests := FlexGroups.of_secure (flexPlans J hh enc fill A pad) (Plain.inputs m q h S bits)
    (sizes_poly pm pq ph) lengths independent nike se allowedH allowedE
  exact flex_of_tests parse v pm pq ph pb positive size fixed small limit room scope uniformKey tests

end DerivedOutput

end Proofs.BeeKEM.Security.Live.Wide.Select.Lottery
