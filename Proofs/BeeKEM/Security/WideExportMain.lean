module

public import Proofs.BeeKEM.Security.WideExportFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Derived

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

open _root_.Proofs.BeeKEM.Security.Wave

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

variable {m q h hh K e S} {ε : Nat → ℝ≥0∞} {A : Actors P bits m q}
    {fill : ∀ z, (P z).SK} {enc : ∀ z, (P z).DK → Bits (bits z)}
    {decode : ∀ z, Bits (bits z) → (P z).SK}
    {len : ∀ z, (P z).SK → Nat}
    {fastH : Batch.NikePrograms P (Random P (Randomness P bits m q h) bits h (sizes m q h)) → Prop}
    {fastE : Batch.SePrograms P (Random P (Randomness P bits m q h) bits h (sizes m q h)) → Prop}

theorem linear_main (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (v : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (queries : ∀ z t, Game.QueryBound (A z t) (q z + 1))
    (scope : Scope m q h hh K e S A)
    (independent : ∀ z, (S z).root = ((S z).pairs.map Prod.fst).prod (S z).pairs)
    (uniformKey : ∀ z, MeasurePreserving (enc z) (S z).keys (uniform (bits z)))
    (lengths : ∀ z x y, len z x = len z y)
    (nike : Averaging.Secure (batch (inputs m q h S bits) bits h (sizes m q h) len).nikeGame
      (fun a ↦ fastH a ∧ Batch.HKR.Admissible a))
    (se : Averaging.Secure (batch (inputs m q h S bits) bits h (sizes m q h) len).encryptionGame
      (fun a ↦ fastE a ∧ Batch.CPA.Admissible len a))
    (allowedH : fastH (Linear.left (rowPlans m q h hh e fill A enc decode)))
    (allowedE : fastE (Linear.right (rowPlans m q h hh e fill A enc decode)))
    (allowedO : fastH (Export.Unified.terminal (rootPlans m q h hh e fill A enc) enc)) :
    UniformSmall (advantage m q h hh K e S A enc decode) ∧
      Reliable m q h hh K e S A enc decode := by
  have tests := Export.Unified.of_secure (rowPlans m q h hh e fill A enc decode)
    (rootPlans m q h hh e fill A enc) (inputs m q h S bits) enc
    (sizes_poly pm pq ph) lengths independent uniformKey nike se allowedH allowedE allowedO
  exact of_tests parse v pm pq ph fixed small queries scope tests

end Proofs.BeeKEM.Security.Live.Wide.Derived
