module

public import Proofs.BeeKEM.Security.RawPlainFamily
public import Proofs.BeeKEM.Security.PlainMain

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Plain.Meter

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

variable {m q h hh K e S} {ε : Nat → ℝ≥0∞} {A : Actors P bits m}
    {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (bits z)}
    {len : ∀ z, (P z).SK → Nat} {unit : Nat → Nat}
    {cert : Raw.Machine.Certificate P (Tapes P bits m q h) bits h (sizes m q h) (budget q)}
    {fastH : Batch.NikePrograms P (Raw.Random P (Tapes P bits m q h) bits h (sizes m q h)) → Prop}
    {fastE : Batch.SePrograms P (Raw.Random P (Tapes P bits m q h) bits h (sizes m q h)) → Prop}
    {fastO : _root_.Proofs.BeeKEM.Security.Wave.Observers P bits
      (Raw.PublicSide P (Tapes P bits m q h) bits h (sizes m q h)) → Prop}

theorem of_scope (v : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (queries : ∀ z, Game.QueryBound (A z) (q z + 1))
    (room : ∀ z, Nat.clog 2 (q z + 2) < h z)
    (scope : ∀ z k, 1 ≤ k → Scope (q := q z) (hh z) (K z) (e z) (S z) (A z) k)
    (independent : ∀ z, (S z).root = ((S z).pairs.map Prod.fst).prod (S z).pairs)
    (lengths : ∀ z x y, len z x = len z y)
    (nike : Averaging.Secure (Raw.batch (inputs m q h S bits) bits h (sizes m q h) len).nikeGame
      (fun a ↦ fastH a ∧ Batch.HKR.Admissible a))
    (se : Averaging.Secure (Raw.batch (inputs m q h S bits) bits h (sizes m q h) len).encryptionGame
      (fun a ↦ fastE a ∧ Batch.CPA.Admissible len a))
    (output : _root_.Proofs.BeeKEM.Security.Wave.OutputSecure (fun z ↦ (S z).root) e
      (fun z ↦ Raw.publicSide (inputs m q h S bits z) (bits z) (h z) (sizes m q h z)
        (budget q z * budget q z)) fastO)
    (c : Raw.Machine.Covers cert unit fastH fastE fastO) (pu : PolyBound unit)
    (valid : cert _ (devices m q h hh e fill A pad)) :
    UniformSmall (advantage m q h hh K e S A) ∧ Reliable m q h hh K e S A := by
  obtain ⟨a, b, o⟩ := c.permitted (V := devices m q h hh e fill A pad)
    (pq.add (PolyBound.const 1)) ph (sizes_poly pm pq ph) (work_poly pm pq ph) pu valid
    (bounded queries)
  exact Plain.of_scope v pm pq ph fixed small queries room scope independent lengths
    nike se output a b o

theorem main (v : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (queries : ∀ z, Game.QueryBound (A z) (q z + 1))
    (room : ∀ z, Nat.clog 2 (q z + 2) < h z)
    (policy : ∀ z, Archive.Policy (A z))
    (independent : ∀ z, (S z).root = ((S z).pairs.map Prod.fst).prod (S z).pairs)
    (lengths : ∀ z x y, len z x = len z y)
    (nike : Averaging.Secure (Raw.batch (inputs m q h S bits) bits h (sizes m q h) len).nikeGame
      (fun a ↦ fastH a ∧ Batch.HKR.Admissible a))
    (se : Averaging.Secure (Raw.batch (inputs m q h S bits) bits h (sizes m q h) len).encryptionGame
      (fun a ↦ fastE a ∧ Batch.CPA.Admissible len a))
    (output : _root_.Proofs.BeeKEM.Security.Wave.OutputSecure (fun z ↦ (S z).root) e
      (fun z ↦ Raw.publicSide (inputs m q h S bits z) (bits z) (h z) (sizes m q h z)
        (budget q z * budget q z)) fastO)
    (c : Raw.Machine.Covers cert unit fastH fastE fastO) (pu : PolyBound unit)
    (valid : cert _ (devices m q h hh e fill A pad)) :
    UniformSmall (advantage m q h hh K e S A) ∧ Reliable m q h hh K e S A := by
  refine of_scope v pm pq ph fixed small queries room ?_ independent lengths
    nike se output c pu valid
  exact fun z k _ ↦ scope_of_policy (hh z) (K z) (e z) (S z) k (queries z) (policy z)

end Proofs.BeeKEM.Security.Live.Wide.Plain.Meter
