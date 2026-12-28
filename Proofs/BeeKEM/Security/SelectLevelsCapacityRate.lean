module

public import Proofs.BeeKEM.Security.SelectLevelsCapacityBound

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay.Ranked

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Cover (touched)
open Neighborhood (Coord)
open Mixed (Seed encode Agrees)
open Nearby (Deck edits different before)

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

variable {R L : Nat} {C : Deck m q h L}

theorem crowded_zero (early : min (i.val+1) (q-1) ≤ R) :
    mass (prob (fun _ ↦ Crowded q h k R i)) = 0 := by
  apply mass_zero
  intro b
  let p := fun (_ : Draw P m q h) ↦ Crowded (m := m) q h k R i
  have empty : Endpoint.actual D f B k p b = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro w hit
    have large := Crowded.large hit
    exact (lt_min large.1 large.2.1).not_ge early
  change (μ).real (Endpoint.actual D f B k p b) = 0
  rw [empty,measureReal_empty]

variable [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]

variable (limit : ∀ tags, Game.QueryBound (A tags) (q+1)) (room : Nat.clog 2 (q+2) < h)
    (locked : ∃ c : Target.Choice m q, i = c.2.2.1 ∧ ∀ tags, Target.Before c (A tags))

include limit room locked in
theorem capacity_error (rich : Rich (origin m q h) C i R (amount R)) :
    ENNReal.ofReal |diff ((C.groups hh k R i).missedRate hh K e f k A i S) -
      diff (prob (fun _ ↦ Mixed.Denied q h k i))| ≤
      ε + ε + mass (prob (fun _ ↦ Crowded q h k R i)) := by
  rw [missed_original _ hh K e f k A i limit room S locked]
  refine signed hh K e f k A S _ _ _ fun b v inj ↦ ?_
  have same := omitted_iff hh K e f k i v.1 v.2 (fun _ ↦ b) (B v.1) (limit _) room inj rich
  constructor
  · exact fun bad ↦ same.mpr ((pending_iff hh K e f k i v.1 v.2 (fun _ ↦ b)
      (B v.1) (limit _) room inj R (amount R)).mpr (.inl bad))
  intro lost
  apply or_iff_not_imp_left.mpr
  exact crowded_of_pending hh K e f k i v.1 v.2 (fun _ ↦ b) (B v.1) (limit _) room inj (same.mp lost)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay.Ranked
