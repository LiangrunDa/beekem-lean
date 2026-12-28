module

public import Proofs.BeeKEM.Security.SelectFinite
public import Proofs.BeeKEM.Security.SelectPartitionFamily
public import Proofs.BeeKEM.Security.PlainFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Nat → Suite} {bits : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
variable {m q h L : Nat → Nat} {hh : ∀ z, 0 < h z}
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit}

abbrev Strategies (m q L : Nat → Nat) := ∀ z, Nat → Plan (m z) (q z) (L z)

def rawPlans (F : Strategies m q L) (hh : ∀ z, 0 < h z) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (fill : ∀ z, (P z).SK) (A : Actors P bits m) (pad : ∀ z, Bits (bits z)) :
    RawGroups.Plans P (Plain.Tapes P bits m q h) bits h (sizes m q h) (budget q) L :=
  fun z k ↦ rawCells (F z k) (hh z) (e z) (fill z) k (A z) (pad z)

def flexPlans (F : Strategies m q L) (hh : ∀ z, 0 < h z) (enc : ∀ z, (P z).DK → Bits (bits z))
    (fill : ∀ z, (P z).SK) (A : Derived.Actors P bits m q) (pad : ∀ z, Bits (bits z)) :
    FlexGroups.Plans P (Plain.Tapes P bits m q h) bits h (sizes m q h) (budget q) L :=
  fun z k ↦ flexCells (F z k) (hh z) (enc z) (fill z) k (A z) (pad z)

variable {F : Strategies m q L} {ε : Nat → ℝ≥0∞} {fill : ∀ z, (P z).SK}
    {pad : ∀ z, Bits (bits z)}

theorem raw_of_tests {A : Actors P bits m}
    (v : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pl : PolyBound L) (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (limit : ∀ z, Game.QueryBound (A z) (q z + 1))
    (room : ∀ z, Nat.clog 2 (q z + 2) < h z)
    (scope : ∀ z k, 1 ≤ k → Original (F z k) (hh z) (K z) (e z) (S z) (A z) k)
    (tests : RawGroups.Small (rawPlans F hh e fill A pad) (Plain.inputs m q h S bits)) :
    UniformSmall (advantage m q h hh K e S A) ∧ Reliable m q h hh K e S A := by
  refine ⟨?_, reliable_of_queries m q h hh K e S v pm pq ph fixed small limit (fun z ↦ (room z).le)⟩
  let p : RawGroups.Rates (budget q) L :=
    fun z k i r ↦ prob (F z k) (hh z) (plain (e z)) (fill z) k (fun _ ↦ A z) (pad z) i r (S z)
  have a := tests.reduce (pq.add (PolyBound.const 1)) pl ph p
    (fun z k _ i r j b ↦ raw_step (F z k) (hh z) (e z) (fill z) k (A z) (pad z) i r j b (v z))
    (fun z k _ i r ↦ last (F z k) (hh z) (plain (e z)) (fill z) k (fun _ ↦ A z)
      (pad z) i r (S z) (fun _ ↦ limit z))
  refine a.mono fun z k hk ↦ ?_
  change ENNReal.ofReal |diff (Plain.rate (q := q z) (hh z) (K z) (e z) (S z) (A z) k)| ≤ _
  rw [raw_start (fill z) (pad z) (v z) (room z) (limit z) (scope z k hk)]

variable {A : Derived.Actors P bits m q} {enc : ∀ z, (P z).DK → Bits (bits z)}
    {decode : ∀ z, Bits (bits z) → (P z).SK}

theorem flex_of_tests (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (v : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pl : PolyBound L) (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (limit : ∀ z t, Game.QueryBound (A z t) (q z + 1))
    (room : ∀ z, Nat.clog 2 (q z + 2) < h z)
    (scope : ∀ z k, 1 ≤ k →
      Scope (F z k) (hh z) (K z) (e z) (Derived.transform (enc z) (decode z)) (S z) (A z) k)
    (uniformKey : ∀ z, MeasurePreserving (enc z) (S z).keys (uniform (bits z)))
    (tests : FlexGroups.Small (flexPlans F hh enc fill A pad) (Plain.inputs m q h S bits)) :
    UniformSmall (Derived.advantage m q h hh K e S A enc decode) ∧
      Derived.Reliable m q h hh K e S A enc decode := by
  refine ⟨?_, Derived.reliable_of_queries v pm pq ph fixed small limit (fun z ↦ (room z).le)⟩
  let p : FlexGroups.Rates (budget q) L :=
    fun z k i r ↦ prob (F z k) (hh z) (derived (enc z)) (fill z) k (A z) (pad z) i r (S z)
  have a := tests.reduce (pq.add (PolyBound.const 1)) pl ph p
    (fun z k _ i r j b ↦ flex_step (F z k) (hh z) (enc z) (fill z) k (A z) (pad z)
      i r j b (v z) (uniformKey z))
    (fun z k _ i r ↦ last (F z k) (hh z) (derived (enc z)) (fill z) k (A z)
      (pad z) i r (S z) (limit z))
  refine a.mono fun z k hk ↦ ?_
  rw [Derived.advantage, Derived.ki, flex_start (fill z) (pad z) (v z) (room z)
    (parse z) (limit z) (scope z k hk)]

end Proofs.BeeKEM.Security.Live.Wide.Select
