module

public import Proofs.BeeKEM.Security.CommonPackFinite
public import Proofs.BeeKEM.Security.CommonReduction

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack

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

abbrev Decoders (P : Nat → Suite) (bits m q h L B : Nat → Nat) :=
  ∀ z, Nat → Decoder (P z) (bits z) (m z) (q z) (h z) (L z) (B z)

def rawPlans (J : Series m q L M) (R : Decoders P bits m q h L B)
    (hh : ∀ z, 0 < h z) (fill : ∀ z, (P z).SK) (pad : ∀ z, Bits (bits z))
    (e : ∀ z, (P z).SK ↪ Bits (bits z)) (A : Actors P bits m) :
    Direct.Plans P (Plain.Tapes P bits m q h) bits h (sizes m q h)
      (fun z ↦ B z * budget q z) :=
  fun z k ↦ AllowedTargets.combine
    (original (J z k) (R z k) (hh z) (fill z) (pad z) (e z) (A z))

def flexPlans (J : Series m q L M) (R : Decoders P bits m q h L B)
    (hh : ∀ z, 0 < h z) (fill : ∀ z, (P z).SK) (pad : ∀ z, Bits (bits z))
    (enc : ∀ z, (P z).DK → Bits (bits z)) (A : Derived.Actors P bits m q) :
    Flex.Plans P (Plain.Tapes P bits m q h) bits h (sizes m q h)
      (fun z ↦ B z * budget q z) :=
  fun z k ↦ AllowedTargets.combine
    (exported (J z k) (R z k) (hh z) (fill z) (pad z) (enc z) (A z))

open Residual
open Lottery (small_add)

variable {C : Nat → Nat} {R : Decoders P bits m q h L B}
variable {J : Series m q L M} {ε : Nat → ℝ≥0∞} {fill : ∀ z, (P z).SK}
    {pad : ∀ z, Bits (bits z)}

theorem raw_of_tests {A : Actors P bits m}
    (v : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pc : PolyBound C) (positive : ∀ z, 0 < M z)
    (size : ∀ z, B z = M z * C z) (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (limit : ∀ z, Game.QueryBound (A z) (q z + 1))
    (room : ∀ z, Nat.clog 2 (q z + 2) < h z)
    (valid : ∀ z k, 1 ≤ k → ∃ use, Sound (J z k) use ∧ Public.Reads use (A z))
    (ok : ∀ z k, 1 ≤ k → Conforms (R z k)
      (active (J z k) (hh z) (plain (e z)) (fill z) (fun _ ↦ A z) (pad z)))
    (tests : Direct.Small (rawPlans J R hh fill pad e A) (Plain.inputs m q h S bits)) :
    Close (rawTotal m q h hh K e S A) (rawPart q (rules J) hh K e S A) ∧ Reliable m q h hh K e S A := by
  refine ⟨?_, reliable_of_queries m q h hh K e S v pm pq ph fixed small limit (fun z ↦ (room z).le)⟩
  refine scale pq ph pc (small_add (small_add tests.keys tests.cipher) tests.final) ?_
  intro z k hk
  obtain ⟨_,validMask,reads⟩ := valid z k hk
  exact raw_signed validMask (R z k) (fill z) (pad z) (v z) (room z) (positive z) (size z)
    (tests.independent z) (limit z) reads (ok z k hk)

variable {A : Derived.Actors P bits m q} {enc : ∀ z, (P z).DK → Bits (bits z)}
    {decode : ∀ z, Bits (bits z) → (P z).SK}

theorem flex_of_tests (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (v : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pc : PolyBound C) (positive : ∀ z, 0 < M z)
    (size : ∀ z, B z = M z * C z) (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (limit : ∀ z t, Game.QueryBound (A z t) (q z + 1))
    (room : ∀ z, Nat.clog 2 (q z + 2) < h z)
    (valid : ∀ z k, 1 ≤ k → ∃ use, Sound (J z k) use ∧ ∀ t, Public.Reads use (A z t))
    (uniformKey : ∀ z, MeasurePreserving (enc z) (S z).keys (uniform (bits z)))
    (ok : ∀ z k, 1 ≤ k → Conforms (R z k)
      (active (J z k) (hh z) (derived (enc z)) (fill z) (A z) (pad z)))
    (tests : Flex.Small (flexPlans J R hh fill pad enc A) (Plain.inputs m q h S bits)) :
    Close (flexTotal hh K e S A enc decode) (flexPart (rules J) hh K e S A enc decode) ∧
      Derived.Reliable m q h hh K e S A enc decode := by
  refine ⟨?_, Derived.reliable_of_queries v pm pq ph fixed small limit (fun z ↦ (room z).le)⟩
  refine scale pq ph pc (small_add tests.keys tests.cipher) ?_
  intro z k hk
  obtain ⟨_,validMask,reads⟩ := valid z k hk
  exact flex_signed validMask (R z k) (fill z) (pad z) (v z) (room z) (positive z) (size z)
    (tests.independent z) (parse z) (limit z) reads (uniformKey z) (ok z k hk)

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack
