module

public import Proofs.BeeKEM.Security.VaryFinite
public import Proofs.BeeKEM.Security.FlexFamily
public import Proofs.BeeKEM.Security.WideExportFamily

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

abbrev Tapes (P : Nat → Suite) (bits m q h : Nat → Nat) :=
  fun z ↦ Reserve (P z) (bits z) (m z) (q z) (h z)

def plans (fill : ∀ z, (P z).SK) (A : Derived.Actors P bits m q)
    (enc : ∀ z, (P z).DK → Bits (bits z)) (pad : ∀ z, Bits (bits z)) :
    Flex.Plans P (Tapes P bits m q h) bits h (sizes m q h) (budget q) :=
  fun z k ↦ programs (hh z) (fill z) k (A z) (enc z) (pad z)

noncomputable def inputs (bits : Nat → Nat) :
    ∀ z, Sources (P z) (Tapes P bits m q h z) :=
  fun z ↦ supply (S z) (bits z) (m z) (q z) (h z)

variable {m q h hh K e S} {ε : Nat → ℝ≥0∞} {A : Derived.Actors P bits m q}
    {fill : ∀ z, (P z).SK} {enc : ∀ z, (P z).DK → Bits (bits z)}
    {decode : ∀ z, Bits (bits z) → (P z).SK}
    {pad : ∀ z, Bits (bits z)}

theorem confidential (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (v : Dual.Consistent K S) (pq : PolyBound q) (ph : PolyBound h)
    (queries : ∀ z t, Game.QueryBound (A z t) (q z + 1))
    (room : ∀ z, Nat.clog 2 (q z + 2) < h z)
    (never : ∀ z t, NeverCompromise (A z t))
    (uniformKey : ∀ z, MeasurePreserving (enc z) (S z).keys (uniform (bits z)))
    (tests : Flex.Small (plans m q h hh fill A enc pad) (inputs m q h S bits)) :
    UniformSmall (Derived.advantage m q h hh K e S A enc decode) := by
  let p : Flex.Rates := fun z k ↦ prob (hh z) (fill z) k (A z) (enc z) (pad z) (S z)
  have a := tests.reduce (pq.add (PolyBound.const 1)) ph p
    (fun z k _ ↦ row_step (hh z) (fill z) k (A z) (enc z) (pad z) (v z))
    (fun z k _ ↦ last (hh z) (fill z) k (A z) (enc z) (pad z) (S z) (uniformKey z) (queries z))
  refine a.mono fun z k _ ↦ ?_
  rw [Derived.advantage, Derived.ki, funext (start (parse z) (fill z) (queries z) (room z)
    (never z) (v z) (hh z) k (enc z) (pad z))]

theorem of_tests (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (v : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (queries : ∀ z t, Game.QueryBound (A z t) (q z + 1))
    (room : ∀ z, Nat.clog 2 (q z + 2) < h z)
    (never : ∀ z t, NeverCompromise (A z t))
    (uniformKey : ∀ z, MeasurePreserving (enc z) (S z).keys (uniform (bits z)))
    (tests : Flex.Small (plans m q h hh fill A enc pad) (inputs m q h S bits)) :
    UniformSmall (Derived.advantage m q h hh K e S A enc decode) ∧
      Derived.Reliable m q h hh K e S A enc decode :=
  ⟨confidential parse v pq ph queries room never uniformKey tests,
    Derived.reliable_of_queries v pm pq ph fixed small queries (fun z ↦ (room z).le)⟩

end Proofs.BeeKEM.Security.Live.Wide.Varying
