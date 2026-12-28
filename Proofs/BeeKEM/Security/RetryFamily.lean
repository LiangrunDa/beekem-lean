module

public import Proofs.BeeKEM.Security.RetryFinite
public import Proofs.BeeKEM.Security.LotteryFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Retry

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Nat → Suite} {bits : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
variable {m q h L M B u a r w : Nat → Nat} {hh : ∀ z, 0 < h z}
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit}

open Residual

abbrev Strategies (m q u L : Nat → Nat) := ∀ z, Nat → Menus (m z) (q z) (u z) (L z)

def scaleSize (u L : Nat → Nat) (z : Nat) := u z * L z

noncomputable def part (J : Strategies m q u L) (hh : ∀ z, 0 < h z)
    (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z)) (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q) : Amount :=
  fun z k ↦ residual (J z k) k (hh z) (K z) (e z) (f z) (S z) (A z)

def rawPlans (J : Strategies m q u L) (hh : ∀ z, 0 < h z) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (fill : ∀ z, (P z).SK) (A : Actors P bits m) (pad : ∀ z, Bits (bits z)) :
    RawGroups.Plans P (Plain.Tapes P bits m q h) bits h (sizes m q h) (budget q) (scaleSize u L) :=
  fun z k ↦ rawSet (J z k) k (hh z) (e z) (fill z) (A z) (pad z)

def flexPlans (J : Strategies m q u L) (hh : ∀ z, 0 < h z) (enc : ∀ z, (P z).DK → Bits (bits z))
    (fill : ∀ z, (P z).SK) (A : Derived.Actors P bits m q) (pad : ∀ z, Bits (bits z)) :
    FlexGroups.Plans P (Plain.Tapes P bits m q h) bits h (sizes m q h) (budget q) (scaleSize u L) :=
  fun z k ↦ flexSet (J z k) k (hh z) (enc z) (fill z) (A z) (pad z)

variable {J : Strategies m q u L} {ε : Nat → ℝ≥0∞} {fill : ∀ z, (P z).SK}
    {pad : ∀ z, Bits (bits z)}

theorem raw_of_tests {A : Actors P bits m}
    (v : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pl : PolyBound L) (pos : ∀ z, 0 < u z)
    (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (limit : ∀ z, Game.QueryBound (A z) (q z + 1))
    (room : ∀ z, Nat.clog 2 (q z + 2) < h z)
    (tests : RawGroups.Small (rawPlans J hh e fill A pad) (Plain.inputs m q h S bits)) :
    Close (rawTotal m q h hh K e S A) (part J hh K e S (fun _ ↦ Data.unchanged) (fun z _ ↦ A z)) ∧ Reliable m q h hh K e S A := by
  refine ⟨?_, reliable_of_queries m q h hh K e S v pm pq ph fixed small limit (fun z ↦ (room z).le)⟩
  refine scale pq ph pl (small_add (small_add tests.keys tests.cipher) tests.final) ?_
  intro z k _
  exact raw_signed (J z k) k (fill z) (pad z) (v z) (room z) (pos z)
    (tests.independent z) (limit z)

variable {A : Derived.Actors P bits m q} {enc : ∀ z, (P z).DK → Bits (bits z)}
    {decode : ∀ z, Bits (bits z) → (P z).SK}

theorem flex_of_tests (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (v : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pl : PolyBound L) (pos : ∀ z, 0 < u z)
    (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (limit : ∀ z t, Game.QueryBound (A z t) (q z + 1))
    (room : ∀ z, Nat.clog 2 (q z + 2) < h z)
    (uniformKey : ∀ z, MeasurePreserving (enc z) (S z).keys (uniform (bits z)))
    (tests : FlexGroups.Small (flexPlans J hh enc fill A pad) (Plain.inputs m q h S bits)) :
    Close (flexTotal hh K e S A enc decode) (part J hh K e S (fun z ↦ Derived.transform (enc z) (decode z)) A) ∧
      Derived.Reliable m q h hh K e S A enc decode := by
  refine ⟨?_, Derived.reliable_of_queries v pm pq ph fixed small limit (fun z ↦ (room z).le)⟩
  refine scale pq ph pl (small_add tests.base.keys tests.base.cipher) ?_
  intro z k _
  exact flex_signed (J z k) k (fill z) (pad z) (v z) (room z) (pos z)
    (tests.base.independent z) (parse z) (limit z) (uniformKey z)

end Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Retry
