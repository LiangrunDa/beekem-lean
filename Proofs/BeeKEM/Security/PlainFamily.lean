module

public import Proofs.BeeKEM.Security.PlainFinite
public import Proofs.BeeKEM.Security.RawFamily
public import Proofs.BeeKEM.Security.WideProtocol

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Plain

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

def plans (fill : ∀ z, (P z).SK) (A : Actors P bits m) (pad : ∀ z, Bits (bits z)) :
    Raw.Plans P (Tapes P bits m q h) bits h (sizes m q h) (budget q) :=
  fun z k ↦ programs (hh z) (e z) (fill z) k (A z) (pad z)

noncomputable def inputs (bits : Nat → Nat) :
    ∀ z, Sources (P z) (Tapes P bits m q h z) :=
  fun z ↦ supply (S z) (bits z) (m z) (q z) (h z)

variable {m q h hh K e S} {ε : Nat → ℝ≥0∞} {A : Actors P bits m}
    {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (bits z)}

theorem confidential (v : Dual.Consistent K S) (pq : PolyBound q) (ph : PolyBound h)
    (queries : ∀ z, Game.QueryBound (A z) (q z + 1))
    (room : ∀ z, Nat.clog 2 (q z + 2) < h z)
    (scope : ∀ z k, 1 ≤ k → Scope (q := q z) (hh z) (K z) (e z) (S z) (A z) k)
    (tests : Raw.Small (plans m q h hh e fill A pad) (inputs m q h S bits)) :
    UniformSmall (advantage m q h hh K e S A) := by
  let p : Raw.Rates (budget q) :=
    fun z k i ↦ prob (hh z) (e z) (fill z) k (A z) (pad z) i (S z)
  have a := tests.reduce (pq.add (PolyBound.const 1)) ph p
    (fun z k _ i ↦ row_step (hh z) (e z) (fill z) k (A z) (pad z) i (v z))
    (fun z k _ i ↦ last (hh z) (e z) (fill z) k (A z) (pad z) i (S z) (queries z))
  refine a.mono fun z k hk ↦ ?_
  change ENNReal.ofReal |diff (rate (q := q z) (hh z) (K z) (e z) (S z) (A z) k)| ≤ _
  rw [start (fill z) (pad z) (v z) (queries z) (room z) (scope z k hk)]

theorem of_tests (v : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (queries : ∀ z, Game.QueryBound (A z) (q z + 1))
    (room : ∀ z, Nat.clog 2 (q z + 2) < h z)
    (scope : ∀ z k, 1 ≤ k → Scope (q := q z) (hh z) (K z) (e z) (S z) (A z) k)
    (tests : Raw.Small (plans m q h hh e fill A pad) (inputs m q h S bits)) :
    UniformSmall (advantage m q h hh K e S A) ∧ Reliable m q h hh K e S A :=
  ⟨confidential v pq ph queries room scope tests, reliable_of_queries m q h hh K e S
    v pm pq ph fixed small queries (fun z ↦ (room z).le)⟩

end Proofs.BeeKEM.Security.Live.Wide.Plain
