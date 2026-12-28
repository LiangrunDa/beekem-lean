module

public import Mathlib.Data.Finset.Sum

public import Proofs.BeeKEM.Security.SelectLevelsMixedGap

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay.Mixed

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Neighborhood (Coord)
open Finset

open Groups Phase.Private.Single

variable (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (f : Transform (Draw P m q h) n) (k : Nat) (A : Derived.Tagged P n m q)
    (i : Slot q)
variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

variable (S : Sources P Unit)
local notation "μ" => law (draws S m q h) (uniform n)
local notation "D" => generate m q h hh K e
local notation "B" => (fun x : Draw P m q h ↦ A (Derived.tags x))
local notation "ε" => repeats S m q h
local notation "prob" => originalRate hh K e f k A S

variable {d : Nat} (pos : 0 < d) (limit : ∀ tags, Game.QueryBound (A tags) (q+1))

include limit in
theorem over_zero (enough : (h+1)^(q-1) ≤ d) :
    mass (prob (fun _ ↦ Over q h k d i)) = 0 := by
  apply mass_zero
  intro b
  let p := fun (_ : Draw P m q h) ↦ Over (m := m) q h k d i
  have empty : Endpoint.actual D f B k p b = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro w hit
    let t := Endpoint.run D f B k b w
    have len : t.log.length ≤ q+1 := (limit _).length ((D).derived f).game k (fun _ ↦ b) w
    exact hit.2.2.not_ge ((priced (t := t) (i := i) hh len hit.1).trans enough)
  change (μ).real (Endpoint.actual D f B k p b) = 0
  rw [empty,measureReal_empty]

variable [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]

variable (room : Nat.clog 2 (q+2) < h)
    (locked : ∃ c : Target.Choice m q, i = c.2.2.1 ∧ ∀ tags, Target.Before c (A tags))

include limit room locked

local notation "miss" => Groups.missedRate (Directory.groups (menu m hh pos i) hh k) hh K e f k A i S
local notation "deny" => originalRate hh K e f k A S (fun _ ↦ Denied q h k i)

theorem error_le :
    ENNReal.ofReal |diff miss - diff deny| ≤ ε + ε + mass (prob (fun _ ↦ Over q h k d i)) := by
  rw [missed_original _ hh K e f k A i limit room S locked]
  exact signed hh K e f k A S _ _ _ fun b w inj ↦
    bounds hh K e f k i w.1 w.2 (fun _ ↦ b) (B w.1) (limit _) room inj pos

theorem error_full (enough : (h+1)^(q-1) ≤ d) :
    ENNReal.ofReal |diff miss - diff deny| ≤ ε + ε := by
  have le := error_le hh K e f k A i S pos limit room locked
  rwa [over_zero hh K e f k A i S limit enough,add_zero] at le

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay.Mixed
