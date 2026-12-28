module

public import Proofs.BeeKEM.Security.SelectLevelsUncachedCancel

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Uncached

open MeasureTheory IdealSecret SingleChallenge
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} {d j k u v : Nat}

open Batch.Path
open Groups (originalRate publicRate)

variable (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n) (fill : P.SK)
    (f : Transform (Draw P m q h) n) (k : Nat) (A : Derived.Tagged P n m q)
    (i : Slot q)

local notation "side" r => mask fill k A i r

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

variable (S : Sources P Unit)

noncomputable def value (r : Nat) :=
  let D := generate m q h hh K e
  diff (fun bit ↦ (law (draws S m q h) (uniform n)).real
    (D.derivedEvent f (fun x ↦ (side r) (Derived.tags x)) k bit))

variable (lim : ∀ ids, Game.QueryBound (A ids) (q+1))

include lim in
theorem empty (b r : Nat) (le : quota m i ≤ b) (bit : Bool) :
    term hh K e fill f k A i S b r bit = 0 := by
  let D := generate m q h hh K e
  have none : Endpoint.actual D f (fun x ↦ (side r) (Derived.tags x)) k
      (active hh K fill k i b) bit = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro ω hit
    exact short hh K e ω.1 f k (fun _ ↦ bit) ω.2 (A (Derived.tags ω.1)) i fill
      (r := r) (lim _) le hit.1 hit.2
  exact (congrArg (Measure.real (law (draws S m q h) (uniform n))) none).trans measureReal_empty

include lim in
theorem above (b : Nat) (le : quota m i ≤ b) :
    slope hh K e fill f k A i S b = 0 := by
  simp only [slope,diff,empty hh K e fill f k A i S lim b _ le,sub_self]

variable [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]

variable (locked : ∃ d : Target.Choice m q, i = d.2.2.1 ∧ ∀ ids, Target.Before d (A ids))
include lim locked

theorem marked (r : Nat) :
    value hh K e fill f k A i S r =
      diff (publicRate hh K e f k (side r) S (Screen.Accept k i.val)) := by
  obtain ⟨d,eq,fix⟩ := locked
  exact Groups.target_score hh K e f k _ i S
    ⟨d,eq,fun ids ↦ before fill _ _ _ (fix ids)⟩ (fun ids ↦ query fill _ _ _ (lim ids))

theorem slope_eq (b : Nat) :
    slope hh K e fill f k A i S b =
      value hh K e fill f k A i S (b+1) - value hh K e fill f k A i S b := by
  rw [marked hh K e fill f k A i S lim locked,marked hh K e fill f k A i S lim locked]
  unfold slope diff
  linear_combination cancel hh K e fill f k A i S b true - cancel hh K e fill f k A i S b false

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Uncached
