module

public import Proofs.BeeKEM.Security.FlexVary
public import Proofs.BeeKEM.Security.VaryMain

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Varying.Meter

open MeasureTheory IdealSecret Batch.Path
open Flex.Machine (Devices Bounded TimedH TimedE timed Certificate Covers)
open scoped ENNReal

variable {P : Nat → Suite} {bits : Nat → Nat}
    (m q h : Nat → Nat) (hh : ∀ z, 0 < h z) (fill : ∀ z, (P z).SK)
    (A : Derived.Actors P bits m q) (enc : ∀ z, (P z).DK → Bits (bits z))
    (pad : ∀ z, Bits (bits z))

def devices : Devices (plans m q h hh fill A enc pad) :=
  fun z k ↦ code (hh z) (fill z) k (A z) (enc z) (pad z)

abbrev work (m q h : Nat → Nat) := fun z ↦ bound (q z) (h z) (sizes m q h z)

variable {m q h hh fill A enc pad} {unit : Nat → Nat}

theorem work_poly (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h) :
    PolyBound (work m q h) :=
  bound_poly pq ph (sizes_poly pm pq ph)

theorem bounded (queries : ∀ z t, Game.QueryBound (A z t) (q z + 1)) :
    Bounded (devices m q h hh fill A enc pad) (work m q h) :=
  fun z k _ ↦ limit (hh z) k (A z) (enc z) (pad z) (fill z) (queries z)

theorem cost (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (pu : PolyBound unit) (queries : ∀ z t, Game.QueryBound (A z t) (q z + 1)) :
    TimedH (devices m q h hh fill A enc pad) unit ∧ TimedE (devices m q h hh fill A enc pad) unit :=
  timed ph (sizes_poly pm pq ph) (work_poly pm pq ph) pu (bounded queries)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
variable {K : ∀ z, Keys (P z)} {S : ∀ z, Sources (P z) Unit} {ε : Nat → ℝ≥0∞}
    {e : ∀ z, (P z).SK ↪ Bits (bits z)} {decode : ∀ z, Bits (bits z) → (P z).SK}
    {cert : Certificate P (Tapes P bits m q h) bits h (sizes m q h) (budget q)}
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
    (c : Covers cert unit fastH fastE) (pu : PolyBound unit)
    (valid : cert _ (devices m q h hh fill A enc pad)) :
    UniformSmall (Derived.advantage m q h hh K e S A enc decode) ∧
      Derived.Reliable m q h hh K e S A enc decode := by
  obtain ⟨a, b⟩ := c.permitted (pq.add (PolyBound.const 1)) ph
    (sizes_poly pm pq ph) (work_poly pm pq ph) pu valid (bounded queries)
  exact Varying.main parse v pm pq ph fixed small queries room never independent uniformKey
    lengths nike se a b

end Proofs.BeeKEM.Security.Live.Wide.Varying.Meter
