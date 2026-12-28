module

public import Proofs.BeeKEM.Security.FocusBound
public import Proofs.BeeKEM.Security.LotteryFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Focus

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Lottery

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

abbrev Series (m q L M : Nat → Nat) := ∀ z k, Tables (m z) (q z) k (L z) (M z)

section Amounts

variable (J : Series m q L M) (hh : ∀ z, 0 < h z)
    (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q)

noncomputable def part : Amount :=
  fun z k ↦ Focus.gap (hh z) (checks (J z k)) (K z) (e z) (f z) (S z) (A z) k

def Protected : Prop :=
  ∀ z k, 1 ≤ k → Safe (checks (J z k)) (hh z) (K z) (e z) (f z) (S z) (A z) k

variable {J hh K e S f A}

theorem Protected.small (safe : Protected J hh K e S f A) :
    UniformSmall (magnitude (part J hh K e S f A)) := by
  refine ⟨_, Negligible.zero, fun z k hk ↦ ?_⟩
  simp only [magnitude, part, (safe z k hk).gap_zero, abs_zero, ENNReal.ofReal_zero, le_refl]

end Amounts

def rawPlans (J : Series m q L M) (hh : ∀ z, 0 < h z) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (fill : ∀ z, (P z).SK) (A : Actors P bits m) (pad : ∀ z, Bits (bits z)) :
    RawGroups.Plans P (Plain.Tapes P bits m q h) bits h (sizes m q h) (budget q) L :=
  fun z k ↦ rawSet (J z k) (hh z) (e z) (fill z) (A z) (pad z)

def flexPlans (J : Series m q L M) (hh : ∀ z, 0 < h z) (enc : ∀ z, (P z).DK → Bits (bits z))
    (fill : ∀ z, (P z).SK) (A : Derived.Actors P bits m q) (pad : ∀ z, Bits (bits z)) :
    FlexGroups.Plans P (Plain.Tapes P bits m q h) bits h (sizes m q h) (budget q) L :=
  fun z k ↦ flexSet (J z k) (hh z) (enc z) (fill z) (A z) (pad z)

variable {J : Series m q L M} {ε : Nat → ℝ≥0∞} {fill : ∀ z, (P z).SK}
    {pad : ∀ z, Bits (bits z)}

theorem raw_of_tests {A : Actors P bits m}
    (v : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pb : PolyBound B) (positive : ∀ z, 0 < M z)
    (size : ∀ z, L z = M z * B z) (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (limit : ∀ z, Game.QueryBound (A z) (q z + 1))
    (room : ∀ z, Nat.clog 2 (q z + 2) < h z)
    (scope : ∀ z k, 1 ≤ k →
      Covered (J z k) (hh z) (K z) (e z) Data.unchanged (S z) (fun _ ↦ A z))
    (tests : RawGroups.Small (rawPlans J hh e fill A pad) (Plain.inputs m q h S bits)) :
    Close (rawTotal m q h hh K e S A) (part J hh K e S (fun _ ↦ Data.unchanged) (fun z _ ↦ A z)) ∧ Reliable m q h hh K e S A := by
  refine ⟨?_, reliable_of_queries m q h hh K e S v pm pq ph fixed small limit (fun z ↦ (room z).le)⟩
  refine scale pq ph pb (small_add (small_add tests.keys tests.cipher) tests.final) ?_
  intro z k hk
  exact raw_signed (fill z) (pad z) (v z) (room z) (positive z) (size z)
    (tests.independent z) (limit z) (scope z k hk)

variable {A : Derived.Actors P bits m q} {enc : ∀ z, (P z).DK → Bits (bits z)}
    {decode : ∀ z, Bits (bits z) → (P z).SK}

theorem flex_of_tests (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (v : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pb : PolyBound B) (positive : ∀ z, 0 < M z)
    (size : ∀ z, L z = M z * B z) (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (limit : ∀ z t, Game.QueryBound (A z t) (q z + 1))
    (room : ∀ z, Nat.clog 2 (q z + 2) < h z)
    (scope : ∀ z k, 1 ≤ k →
      Covered (J z k) (hh z) (K z) (e z) (Derived.transform (enc z) (decode z)) (S z) (A z))
    (uniformKey : ∀ z, MeasurePreserving (enc z) (S z).keys (uniform (bits z)))
    (tests : FlexGroups.Small (flexPlans J hh enc fill A pad) (Plain.inputs m q h S bits)) :
    Close (flexTotal hh K e S A enc decode) (part J hh K e S (fun z ↦ Derived.transform (enc z) (decode z)) A) ∧
      Derived.Reliable m q h hh K e S A enc decode := by
  refine ⟨?_, Derived.reliable_of_queries v pm pq ph fixed small limit (fun z ↦ (room z).le)⟩
  refine scale pq ph pb (small_add tests.base.keys tests.base.cipher) ?_
  intro z k hk
  exact flex_signed (fill z) (pad z) (v z) (room z) (positive z) (size z)
    (tests.base.independent z) (parse z) (limit z) (scope z k hk) (uniformKey z)

end Proofs.BeeKEM.Security.Live.Wide.Select.Focus
