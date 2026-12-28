module

public import Proofs.BeeKEM.Security.CostRepeatLaw
public import Proofs.BeeKEM.Security.RepeatedFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Cost.Repeat

open Live MeasureTheory IdealSecret Batch.Path
open _root_.Proofs.BeeKEM.Security.Live.Repeated
open scoped ENNReal

section Single

variable {P : Suite} {n q : Nat} [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
    [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]
    {K : Keys P} {e : P.SK ↪ Bits n} {S : Sources P Unit}
    {A : Game.Player Bool (Pair.Response P n)} {k : Nat}

theorem identity (v : Two.Consistent S K) (fill : P.SK) (queries : Game.QueryBound A (q+1))
    (scope : ∀ᵐ x ∂draws S q, Allowed K e k A x) :
    (generate q K e).controller.source.game.ki (SingleChallenge.law (draws S q) (uniform n)) A k =
      |2 * ((q+1 : Nat) : ℝ) *
        (4 * (diff (probH S e fill A k q) + diff (probE S e fill A k q)) +
          diff (probOut S e fill A k q))| := by
  rw [Repeated.identity v (realizes v fill scope) queries]
  simp only [diff, hk_law, se_law, output_law]

theorem bound (v : Two.Consistent S K) (fill : P.SK) (queries : Game.QueryBound A (q+1))
    (scope : ∀ᵐ x ∂draws S q, Allowed K e k A x) :
    (generate q K e).controller.source.game.ki (SingleChallenge.law (draws S q) (uniform n)) A k ≤
      2 * ((q+1 : Nat) : ℝ) *
        expense (probH S e fill A k q) (probE S e fill A k q) (probOut S e fill A k q) := by
  rw [expense_eq]
  exact reduce v (realizes v fill scope) queries

theorem series_bound (v : Two.Consistent S K) (fill : P.SK) {tail : Fork.Tail P n}
    (policy : Series.Policy tail) (queries : Game.QueryBound (Series.player tail) (q+1))
    (e : P.SK ↪ Bits n) (k : Nat) :
    let A := Series.player tail
    (generate q K e).controller.source.game.ki (SingleChallenge.law (draws S q) (uniform n)) A k ≤
      2 * ((q+1 : Nat) : ℝ) *
        expense (probH S e fill A k q) (probE S e fill A k q) (probOut S e fill A k q) :=
  bound v fill queries (ae_of_all _ fun x ↦ allowed K e k x policy queries)

end Single

section Timing

variable {P : Nat → Suite} {bits : Nat → Nat} (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (fill : ∀ z, (P z).SK) (A : Players Bool P bits) (q unit : Nat → Nat)

def Timed : Prop :=
  ∃ bound, PolyBound bound ∧ ∀ z k, Within (e z) (fill z) (A z) k (q z) (unit z) (bound z)

variable {e fill A q unit}

theorem timed (poly : PolyBound q) (hu : PolyBound unit)
    (queries : ∀ z, Game.QueryBound (A z) (q z+1)) : Timed e fill A q unit :=
  ⟨_, (steps_poly poly).mul hu, fun z k ↦ within (e z) (fill z) (A z) k (queries z) (unit z)⟩

end Timing

section Family

variable {P : Nat → Suite} {bits : Nat → Nat}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
    (S : ∀ z, Sources (P z) Unit) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (fill : ∀ z, (P z).SK) (A : Players Bool P bits) (q unit : Nat → Nat)

def Small : Prop :=
  UniformSmall (fun z k ↦ ENNReal.ofReal |diff (probH (S z) (e z) (fill z) (A z) k (q z))|) ∧
  UniformSmall (fun z k ↦ ENNReal.ofReal |diff (probE (S z) (e z) (fill z) (A z) k (q z))|) ∧
  UniformSmall (fun z k ↦ ENNReal.ofReal |diff (probOut (S z) (e z) (fill z) (A z) k (q z))|)

theorem tests_iff : Small S e fill A q ↔ Tests S q (family e q fill A) := by
  simp only [Small, Tests, family, diff, hk_law, se_law, output_law]

variable {S e fill A q unit} {K : ∀ z, Keys (P z)} {ε : Nat → ℝ≥0∞}

theorem main (v : Dual.Consistent K S) (poly : PolyBound q) (hu : PolyBound unit)
    (fixed : Dual.Fixed S ε) (small : Negligible ε) {tail : ∀ z, Fork.Tail (P z) (bits z)}
    (scope : ∀ z, Series.Policy (tail z))
    (queries : ∀ z, Game.QueryBound (Series.player (tail z)) (q z + 1))
    (tests : Small S e fill (fun z ↦ Series.player (tail z)) q) :
    let A := fun z ↦ Series.player (tail z)
    let D := protocol K e S q
    Timed e fill A q unit ∧ D.experiment.Indistinguishable A ∧
      (D.runs A).Correct D.experiment.law :=
  ⟨timed poly hu queries, Repeated.main v poly fixed small scope queries
    ((tests_iff _ _ _ _ _).mp tests)⟩

end Family
end Proofs.BeeKEM.Security.Cost.Repeat
