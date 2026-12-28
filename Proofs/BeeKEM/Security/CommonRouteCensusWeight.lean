module

public import Proofs.BeeKEM.Security.CommonRouteCensusRate

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Census

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {X : Type} {P : Suite} {n m q h k L M : Nat}

open Mass (tracked track Hit probe Strong)

variable (R : Branch P m q h X) (J : X → Design m q k L M) (p : Residual.Rule m)

def observe (r : Fin L) (i : X) := probe (J i) p r

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable (S : Sources P Unit) (A : Derived.Tagged P n m q)

structure Audit : Prop where
  permits : Mass.Admits p k
  count : ∀ i t, t.guess = true → p t = true → (J i).ok t = true →
    (Finset.univ.filter fun r ↦ (J i).choose t r).card = M
  paths : ∀ᵐ x ∂draws S m q h,
    ∃ use, Strong (J (R x)) p use ∧ Public.Reads use (A (Derived.tags x))

variable {R J p S A} (audit : Audit R J p S A)
    {hh : 0 < h} {K : Keys P} {e : P.SK ↪ Bits n}
    {f : Transform (Draw P m q h) n} {g : MapKey P n}

include audit

theorem Audit.reads : Reads R J S A := by
  filter_upwards [audit.paths] with x hx
  obtain ⟨use,good,read⟩ := hx
  exact ⟨use,good.sound,read⟩

theorem Audit.ready (limit : ∀ t, Game.QueryBound (A t) (q+1))
    (room : Nat.clog 2 (q+2) < h) (r : Fin L) :
    Ready R (observe J p r) hh k (tracked A) S K e f := by
  filter_upwards [audit.paths] with x hx
  obtain ⟨_,good,_⟩ := hx
  intro y score
  let D := generate m q h hh K e
  let B := tracked A (Derived.tags x)
  let T := Public.visible ((D.derived f).game.run B k (fun _ ↦ false) (x,y))
  have bound : Game.QueryBound B (q+1) := Mass.queries (limit _)
  have log := Timing.actual_derived D k (x,y) (fun _ ↦ false) B f
  obtain ⟨roster,free⟩ := good.enough r T log score
  have src := sources_of_roster ((J (R x)).mask r) hh K e f k x y _ B bound room roster
  exact ⟨passed_of_sources _ hh K e f k x y _ B bound room src,
    listed_of_wallet _ hh K e f k x y _ B bound free⟩

variable [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

theorem Audit.weight (D : Data (User m) (Draw P m q h) P n) (f : Transform (Draw P m q h) n)
    (limit : ∀ t, Game.QueryBound (A t) (q+1)) (b : Bool) :
    ∑ r, (law (draws S m q h) (uniform n)).real
      (event R (observe J p r) (D.derivedView f (fun x ↦ tracked A (Derived.tags x)) k) (cut q b)) =
    M * hit R J p D f A S b := by
  let T := D.derivedView f (fun x ↦ tracked A (Derived.tags x)) k
  let E := phase D f (tracked A) k (fun x ↦ Hit (J (R x)).ok p) b
  let ν := law (draws S m q h) (uniform n)
  let play := fun w : Coins (Draw P m q h) (Bits n) ↦ (T w.1).eval (ReadTree.cut (cut q b) w.2)
  rw [hit, endpoint D f (tracked A) k _ S (fun t ↦ Mass.queries (limit t)) b]
  refine Lottery.measure_sum ν E _ (fun w ↦ (J (R w.1)).choose (play w))
    (memory _ _ _ _ _ _).measurableSet (fun _ ↦ (past _ _ _ _).measurableSet) ?_ ?_
  · intro w hw
    exact audit.count _ _ hw.1.1 hw.1.2 hw.2
  · intro w r
    exact Mass.probe_iff (J (R w.1)) p r (play w)

variable (fill : P.SK) (pad : Bits n)
    (limit : ∀ t, Game.QueryBound (A t) (q+1))

include limit

theorem Audit.last (r : Fin L) :
    diff (rate R (observe J p r) hh g fill k (tracked A) pad S (q+1)) = 0 := by
  apply Route.last _ _ _ _ _ _ _ _ _ (fun t ↦ Mass.queries (limit t))
  filter_upwards [audit.paths] with x hx
  obtain ⟨use,good,read⟩ := hx
  exact ⟨use,good.includes r,Mass.reads read⟩

variable [Countable X]

theorem Audit.weighted (go : Matches g e f) (v : Two.Consistent S K)
    (room : Nat.clog 2 (q+2) < h) (stable : Uniform R J) :
    (M : ℝ) * diff (hit R J p (generate m q h hh K e) f A S) =
      ∑ r : Fin L, diff (rate R (observe J p r) hh g fill k (tracked A) pad S 0) := by
  let D := generate m q h hh K e
  have bound : ∀ t, Game.QueryBound (tracked A t) (q+1) := fun t ↦ Mass.queries (limit t)
  have bridge (b : Bool) :
      ∑ r : Fin L, rate R (observe J p r) hh g fill k (tracked A) pad S 0 b =
      M * hit R J p D f A S b := by
    rw [← audit.weight D f limit b]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have same : Stable R (observe J p r) := stable r
    exact (start (hh := hh) fill pad go v bound room same (audit.ready limit room r)
      (fun i ↦ Mass.guess (J i) p r) b).symm
  simp only [diff, Finset.sum_sub_distrib, bridge, D, mul_sub]

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Census
