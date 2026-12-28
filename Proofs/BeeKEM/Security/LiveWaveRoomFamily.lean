module

public import Proofs.BeeKEM.Security.LiveWaveLinear
public import Proofs.BeeKEM.Security.LiveWaveRoomStep

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wave.Room

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open _root_.Proofs.BeeKEM.Security.Wave (Observers)
open scoped ENNReal

section Finite

variable {P : Suite} {n m p : Nat}
    [MeasurableSpace P.PK] [MeasurableSpace P.SK] [MeasurableSpace P.DK]
    [MeasurableSpace P.Coins] [Countable P.PK] [Countable P.SK] [Countable P.DK]
    [Countable P.Coins] [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]
    {S : Sources P Unit} {K : Keys P} {tail : Tail (Fin (m+1)) P n}

theorem finite_bound (v : Two.Consistent S K) (e : P.SK ↪ Bits n) (fill : P.SK)
    (k : Nat) (ok : Policy m tail) (rest : ∀ hist, (tail hist).Within p) :
    let q := capacity m p
    let h := Nat.clog 2 (m+2)
    let A := player tail
    let D := Wide.rowTest (positive m) e fill k A q
    let F := Wide.rootTest (positive m) e fill k A q
    let R := Wide.source S n m q h
    (Wide.generate m q h (positive m) K e).controller.source.game.ki
      (law (Wide.draws S m q h) (uniform n)) A k ≤
      2 * ((q+1 : Nat) : ℝ) * h * (|diff (Linear.testH D R)| + |diff (Linear.testE D R)|) +
        ((q+1 : Nat) : ℝ) * |diff (Linear.testOut F R)| :=
  Wide.linear_bound v fill (total_bound rest)
    (Filter.Eventually.of_forall fun _ ↦ multi _ k ok)

end Finite

variable {P : Nat → Suite} {bits m p : Nat → Nat}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

theorem scope (p : Nat → Nat) (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (S : ∀ z, Sources (P z) Unit) {tail : Tails P bits m} (ok : ∀ z, Policy (m z) (tail z)) :
    Wide.Scope m (budget m p) (height m) (heightPos m) K e S (actors tail) :=
  fun z k _ ↦ Filter.Eventually.of_forall fun _ ↦ multi _ k (ok z)

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit} {ε : Nat → ℝ≥0∞}
    {fill : ∀ z, (P z).SK} {len : ∀ z, (P z).SK → Nat}
    {tail : Tails P bits m}
    {fastH : Batch.NikePrograms P (tape P bits m p) → Prop}
    {fastE : Batch.SePrograms P (tape P bits m p) → Prop}
    {fastO : Observers P bits (side P bits m p) → Prop}

theorem of_tests (v : Dual.Consistent K S) (pm : PolyBound m) (pp : PolyBound p)
    (fixed : Dual.Fixed S ε) (small : Negligible ε) (ok : ∀ z, Policy (m z) (tail z))
    (rest : ∀ z h, (tail z h).Within (p z))
    (tests : Linear.Small (rows p e fill tail) (roots p e fill tail) (inputs bits m p S)) :
    Secure p K e S tail :=
  Wide.linear_of_tests v pm (budget_poly pm pp) (height_poly pm) fixed small
    (queries rest) (scope p K e S ok) tests

theorem main (v : Dual.Consistent K S) (pm : PolyBound m) (pp : PolyBound p)
    (fixed : Dual.Fixed S ε) (small : Negligible ε) (ok : ∀ z, Policy (m z) (tail z))
    (rest : ∀ z h, (tail z h).Within (p z))
    (games : Games p e S fill len tail fastH fastE fastO) :
    Secure p K e S tail :=
  of_scope v pm pp fixed small (scope p K e S ok) rest games

end Proofs.BeeKEM.Security.Live.Wave.Room
