module

public import Proofs.BeeKEM.Security.VaryFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Varying

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Nat → Suite} {bits : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
variable (m q h : Nat → Nat) (hh : ∀ z, 0 < h z)
    (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (S : ∀ z, Sources (P z) Unit)

variable {m q h hh K e S} {ε : Nat → ℝ≥0∞} {A : Derived.Actors P bits m q}
    {fill : ∀ z, (P z).SK} {enc : ∀ z, (P z).DK → Bits (bits z)}
    {decode : ∀ z, Bits (bits z) → (P z).SK}
    {pad : ∀ z, Bits (bits z)}
    {len : ∀ z, (P z).SK → Nat}
    {fastH : Batch.NikePrograms P (Flex.Random P (Tapes P bits m q h) bits h (sizes m q h)) → Prop}
    {fastE : Batch.SePrograms P (Flex.Random P (Tapes P bits m q h) bits h (sizes m q h)) → Prop}

theorem main (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (v : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (queries : ∀ z t, Game.QueryBound (A z t) (q z + 1))
    (room : ∀ z, Nat.clog 2 (q z + 2) < h z)
    (never : ∀ z t, NeverCompromise (A z t))
    (independent : ∀ z, (S z).root = ((S z).pairs.map Prod.fst).prod (S z).pairs)
    (uniformKey : ∀ z, MeasurePreserving (enc z) (S z).keys (uniform (bits z)))
    (lengths : ∀ z x y, len z x = len z y)
    (nike : Averaging.Secure (Flex.batch (inputs m q h S bits) bits h (sizes m q h) len).nikeGame
      (fun a ↦ fastH a ∧ Batch.HKR.Admissible a))
    (se : Averaging.Secure (Flex.batch (inputs m q h S bits) bits h (sizes m q h) len).encryptionGame
      (fun a ↦ fastE a ∧ Batch.CPA.Admissible len a))
    (allowedH : fastH (Flex.left (plans m q h hh fill A enc pad)))
    (allowedE : fastE (Flex.right (plans m q h hh fill A enc pad))) :
    UniformSmall (Derived.advantage m q h hh K e S A enc decode) ∧
      Derived.Reliable m q h hh K e S A enc decode := by
  have tests := Flex.of_secure (plans m q h hh fill A enc pad) (inputs m q h S bits)
    (sizes_poly pm pq ph) lengths independent nike se allowedH allowedE
  exact of_tests parse v pm pq ph fixed small queries room never uniformKey tests

end Proofs.BeeKEM.Security.Live.Wide.Varying
