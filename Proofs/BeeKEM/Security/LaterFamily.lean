module

public import Proofs.BeeKEM.Security.LaterFinite
public import Proofs.BeeKEM.Security.FlexTwinFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Later

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Varying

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

def plans (fill : ∀ z, (P z).SK) (A : Derived.Actors P bits m q)
    (enc : ∀ z, (P z).DK → Bits (bits z)) (pad : ∀ z, Bits (bits z)) :
    Flex.Twin.Plans P (Tapes P bits m q h) bits h (sizes m q h) (budget q) :=
  fun z k ↦ programs (hh z) (fill z) k (A z) (enc z) (pad z)

variable {m q h hh K e S} {ε : Nat → ℝ≥0∞} {A : Derived.Actors P bits m q}
    {fill : ∀ z, (P z).SK} {enc : ∀ z, (P z).DK → Bits (bits z)}
    {decode : ∀ z, Bits (bits z) → (P z).SK}
    {pad : ∀ z, Bits (bits z)}

theorem confidential (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (v : Dual.Consistent K S) (pq : PolyBound q) (ph : PolyBound h)
    (queries : ∀ z t, Game.QueryBound (A z t) (q z + 1))
    (room : ∀ z, Nat.clog 2 (q z + 2) < h z)
    (scope : ∀ z k, 1 ≤ k →
      Scope (hh z) (K z) (e z) (enc z) (decode z) (S z) (A z) k)
    (uniformKey : ∀ z, MeasurePreserving (enc z) (S z).keys (uniform (bits z)))
    (tests : Flex.Twin.Small (plans m q h hh fill A enc pad) (Varying.inputs m q h S bits)) :
    UniformSmall (Derived.advantage m q h hh K e S A enc decode) := by
  let p : Flex.Twin.Rates (budget q) :=
    fun z k i ↦ prob (hh z) (fill z) k (A z) (enc z) (pad z) i (S z)
  have a := tests.reduce (pq.add (PolyBound.const 1)) ph p
    (fun z k _ i ↦ row_step (hh z) (fill z) k (A z) (enc z) (pad z) i (v z))
    (fun z k _ i ↦ last (hh z) (fill z) k (A z) (enc z) (pad z) i (S z) (uniformKey z) (queries z))
  refine a.mono fun z k hk ↦ ?_
  rw [Derived.advantage, Derived.ki, start (fill z) (pad z) (parse z)
    (v z) (queries z) (room z) (scope z k hk)]

theorem of_tests (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (v : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (queries : ∀ z t, Game.QueryBound (A z t) (q z + 1))
    (room : ∀ z, Nat.clog 2 (q z + 2) < h z)
    (scope : ∀ z k, 1 ≤ k →
      Scope (hh z) (K z) (e z) (enc z) (decode z) (S z) (A z) k)
    (uniformKey : ∀ z, MeasurePreserving (enc z) (S z).keys (uniform (bits z)))
    (tests : Flex.Twin.Small (plans m q h hh fill A enc pad) (Varying.inputs m q h S bits)) :
    UniformSmall (Derived.advantage m q h hh K e S A enc decode) ∧
      Derived.Reliable m q h hh K e S A enc decode :=
  ⟨confidential parse v pq ph queries room scope uniformKey tests,
    Derived.reliable_of_queries v pm pq ph fixed small queries (fun z ↦ (room z).le)⟩

end Proofs.BeeKEM.Security.Live.Wide.Later
