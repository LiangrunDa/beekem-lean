module

public import Proofs.BeeKEM.Security.SelectLevelsFoldFilterScore

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Folded

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (Program Programs clipped clipped_le clipped_pos)
open Levels.Online
open Phase.Learning.Meter (Generator)

namespace RosterCases

open Varying (height poly_height)
open Registration
open RosterTest
open TracePlan (InitialClear Unseen extra)
open Folded.Threshold (overdue_iff)

open Spot (Score Additive)

variable (d : Target.Selectors m q) (F : Score m)

def three (d : Target.Selectors m q) (F : Score m) : Prop :=
  low (q := q) F (cold d) ∧ low (q := q) F (past d) ∧ low (q := q) F (future d)

def four (d : Target.Selectors m q) (F : Score m) : Prop :=
  three d F ∧ low (q := q) F (outside d)

def Transfers (q : Nat → Nat) (F : Score m) : Prop :=
  ∀ {p r : PublicEvent m}, RealIff q p r → (low (q := q) F p ↔ low (q := q) F r)

theorem separate (move : Transfers q F) (each : ∀ a, low (q := q) F (part d a)) :
    four d F :=
  ⟨⟨(move (cold_iff d)).mp (each 0),(move (past_iff d)).mp (each 1),
    (move (future_iff d)).mp (each 2)⟩,(move (outside_iff d)).mp (each 3)⟩

variable (move : Transfers q F) (add : ∀ z k, Additive (F z k))
include move add

theorem three_core (yes : three d F) : low (q := q) F (core d) :=
  combine d F add ((move (cold_iff d)).mpr yes.1) ((move (past_iff d)).mpr yes.2.1)
    ((move (future_iff d)).mpr yes.2.2)

theorem three_initial (yes : three d F) : low (q := q) F (initialHit d) :=
  (move (initial_parts d)).mp (three_core d F move add yes)

theorem four_overdue (yes : four d F) : low (q := q) F (overdue d) :=
  total d F add (three_core d F move add yes.1) ((move (outside_iff d)).mpr yes.2)

end RosterCases

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Folded
