module

public import Proofs.BeeKEM.Security.SelectLevelsFoldMarkGate

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads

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

open Varying (height poly_height)
open Registration
open Phase.Private.Binary.Universal (freeze freeze_raw freeze_flex)
open Phase.Private.Window.Sampler.Bucket (half)
open Family.Policies

variable {r : Nat → Nat}

open Pinned (Schedule)
open Pinned.Ancestry (Tokens)
open Spot (component variation Score Additive)
open FinalTests (event)

def first (q : Nat → Nat) : Schedule q :=
  ⟨fun _ ↦ 1,fun _ ↦ le_rfl,fun _ ↦ by omega⟩

variable (pq : PolyBound q) (u : Spot.Test m q)

def TaggedRun.restrict (a : TaggedRun P bits m q) : TaggedRun P bits m q where
  flags := a.flags
  C := Pinned.selectFlex pq (first q) u a.C
  ordered := by
    intro z j tags
    simp only [Pinned.selectFlex,FinalTests.flex_player]
    exact (a.ordered z j tags).wrap _

def PlainRun.restrict (a : PlainRun P bits m q) : PlainRun P bits m q where
  flags := a.flags
  C := Pinned.selectRaw pq (first q) u a.C
  ordered := by
    intro z j
    simp only [Pinned.selectRaw,FinalTests.raw_player]
    exact (a.ordered z j).wrap _

open Finset in
theorem largest (d : Target.Selectors m q) (G : Grouping m q) (F : Score m)
    (add : ∀ z k, Additive (F z k)) :
    ∃ j : Pinned.Choice G, ∀ z,
      ENNReal.ofReal |F z 1 (event u z 1)| ≤ (G.size z : ℝ≥0∞) *
        ENNReal.ofReal |component d (event u) G F z 1 (j z)| := by
  obtain ⟨j,top⟩ := Pinned.largest d G (event u) F (first q)
  refine ⟨j,fun z ↦ ?_⟩
  have eq : F z 1 (event u z 1) = ∑ a, component d (event u) G F z 1 a := by
    simpa only [mem_univ,and_true,component] using
      (add z 1).cells (event u z 1) (Spot.label d G z 1) univ
  rw [eq]
  have bound := (abs_sum_le_sum_abs _ _).trans (top z)
  simpa only [first,ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast] using
    ENNReal.ofReal_le_ofReal bound

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
