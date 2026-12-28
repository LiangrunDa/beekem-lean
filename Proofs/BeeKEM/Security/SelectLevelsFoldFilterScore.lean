module

public import Proofs.BeeKEM.Security.SelectLevelsFoldFilterParts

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

def core : PublicEvent m := fun z k t ↦
  part d 0 z k t ∨ part d 1 z k t ∨ part d 2 z k t

def low {q : Nat → Nat} (F : Score m) (p : PublicEvent m) :=
  WindowSmall q (fun z k ↦ F z k (p z k))

theorem joint (z k : Nat) : overdue d z k = fun t ↦ core d z k t ∨ part d 3 z k t := by
  funext t
  apply propext
  rw [partition d,core]
  constructor
  · rintro ⟨a,yes⟩
    fin_cases a
    · exact .inl (.inl yes)
    · exact .inl (.inr (.inl yes))
    · exact .inl (.inr (.inr yes))
    exact .inr yes
  rintro ((yes|yes|yes)|yes) <;> exact ⟨_,yes⟩

theorem apart_core (z k t) (last : part d 3 z k t) : ¬ core d z k t := by
  rintro (x|x|x) <;> exact apart d (by decide) z k t x last

variable (add : ∀ z k, Additive (F z k))
include add

theorem core_score (z k : Nat) : F z k (core d z k) =
    F z k (part d 0 z k) + (F z k (part d 1 z k) + F z k (part d 2 z k)) := by
  unfold core
  rw [(add z k).2 (part d 0 z k) (fun t ↦ part d 1 z k t ∨ part d 2 z k t),
    (add z k).2 (part d 1 z k) (part d 2 z k)]
  · exact apart d (by decide : (2 : Fin 4) ≠ 1) z k
  rintro t (x | x) <;> exact apart d (by decide) _ _ _ x

theorem score (z k : Nat) : F z k (overdue d z k) =
    F z k (part d 0 z k) + (F z k (part d 1 z k) + F z k (part d 2 z k)) +
      F z k (part d 3 z k) := by
  rw [joint d,(add z k).2 _ _ (apart_core d z k),core_score d F add]

theorem combine (first : low (q := q) F (part d 0)) (second : low (q := q) F (part d 1))
    (third : low (q := q) F (part d 2)) : low (q := q) F (core d) := by
  simp only [low,core_score d F add]
  exact WindowSmall.plus first (WindowSmall.plus second third)

theorem total (start : low (q := q) F (core d)) (last : low (q := q) F (part d 3)) :
    low (q := q) F (overdue d) := by
  simp only [low,joint d,fun z k ↦ (add z k).2 _ _ (apart_core d z k)]
  exact WindowSmall.plus start last

end RosterCases

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Folded
