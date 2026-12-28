module

public import Proofs.BeeKEM.Security.LiveWaveRoundSafe
public import Proofs.BeeKEM.Security.WideScaling
public import Proofs.BeeKEM.Security.WideLinear

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wave

open MeasureTheory IdealSecret SingleChallenge Batch.Path

def capacity (m p : Nat) : Nat := p + m + m*(m+1)/2

theorem total_bound {P : Suite} {m p n : Nat} {tail : Tail (Fin (m+1)) P n}
    (rest : ∀ hist, (tail hist).Within p) : Game.QueryBound (player tail) (capacity m p + 1) := by
  rw [show capacity m p + 1 = p + setupCost m by unfold capacity setupCost; omega]
  exact bound rest

abbrev budget (m p : Nat → Nat) := fun z ↦ capacity (m z) (p z)
abbrev height (m : Nat → Nat) := fun z ↦ Nat.clog 2 (m z + 2)
abbrev heightPos (m : Nat → Nat) : ∀ z, 0 < height m z := fun z ↦ positive (m z)

theorem height_poly {m : Nat → Nat} (pm : PolyBound m) : PolyBound (height m) :=
  (pm.add (PolyBound.const 2)).clog_two

theorem budget_poly {m p : Nat → Nat} (pm : PolyBound m) (pp : PolyBound p) :
    PolyBound (budget m p) := by
  obtain ⟨a, i, lim⟩ := (pp.add pm).add (pm.mul (pm.add (PolyBound.const 1)))
  exact ⟨a, i, fun z hz ↦ (Nat.add_le_add_left (Nat.div_le_self _ _) _).trans (lim z hz)⟩

section Finite

variable {P : Suite} {n m p : Nat}
    [MeasurableSpace P.PK] [MeasurableSpace P.SK] [MeasurableSpace P.DK]
    [MeasurableSpace P.Coins] [Countable P.PK] [Countable P.SK] [Countable P.DK]
    [Countable P.Coins] [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]
    {S : Sources P Unit} {K : Keys P} {tail : Tail (Fin (m+1)) P n}

theorem finite_bound (v : Two.Consistent S K) (e : P.SK ↪ Bits n) (fill : P.SK)
    (k : Nat) (ok : Policy tail) (rest : ∀ hist, (tail hist).Within p) :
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

abbrev Tails (P : Nat → Suite) (bits m : Nat → Nat) :=
  ∀ z, Tail (Fin (m z + 1)) (P z) (bits z)

variable {P : Nat → Suite} {bits m p : Nat → Nat}

def actors (tail : Tails P bits m) : Wide.Actors P bits m := fun z ↦ player (tail z)

theorem queries {tail : Tails P bits m} (rest : ∀ z hist, (tail z hist).Within (p z)) :
    ∀ z, Game.QueryBound (actors tail z) (budget m p z + 1) :=
  fun z ↦ total_bound (rest z)

section Scope

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

theorem scope (p : Nat → Nat) (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (S : ∀ z, Sources (P z) Unit) {tail : Tails P bits m} (ok : ∀ z, Policy (tail z)) :
    Wide.Scope m (budget m p) (height m) (heightPos m) K e S (actors tail) :=
  fun z k _ ↦ Filter.Eventually.of_forall fun _ ↦ multi _ k (ok z)

end Scope

namespace Round

abbrev Judges (P : Nat → Suite) (bits m : Nat → Nat) :=
  ∀ z, Judge (Fin (m z + 1)) (P z) (bits z)

abbrev cost (m : Nat → Nat) := fun z ↦ 2 * (m z + 1)

theorem cost_poly (pm : PolyBound m) : PolyBound (cost m) :=
  (PolyBound.const 2).mul (pm.add (PolyBound.const 1))

def tails (guess : Judges P bits m) : Tails P bits m :=
  fun z ↦ requests (guess z) (List.finRange (m z + 1))

theorem tails_ok (guess : Judges P bits m) : ∀ z, Policy (tails guess z) :=
  fun _ ↦ policy _ _

theorem tails_bound (guess : Judges P bits m) :
    ∀ z hist, (tails guess z hist).Within (cost m z) := by
  intro z
  simpa only [tails, cost, List.length_finRange] using
    within (guess z) (List.finRange (m z + 1))

end Round
end Proofs.BeeKEM.Security.Live.Wave
