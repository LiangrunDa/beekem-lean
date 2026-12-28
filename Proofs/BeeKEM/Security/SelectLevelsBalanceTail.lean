module

public import Proofs.BeeKEM.Security.SelectLevelsBalanceSweep

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (clipped clipped_le clipped_pos)
open Varying (height poly_height)

namespace FinalTests

open Agreement
open EndFilter (Test wrap scored)

variable {r : Nat → Nat} {d : Target.Selectors m q} {u : Spot.Test m q}
    {w : Nat → Nat} {z k : Nat}

open Attention (Slowly Law remaining Diffuse)
open Exclusion (Prior)

noncomputable def tail (pq : PolyBound q) (W : Law m) (d : Target.Selectors m q)
    (D : Nat → Prior m q) (R U : Nat → Nat) : PublicEvent m :=
  Exclusion.rest (remaining W d R) (Exclusion.together d (VolumeBooks.tests pq d D)) U

variable (pq : PolyBound q) (W : Law m) (d : Target.Selectors m q)
    (D : Nat → Prior m q) {R : Nat → Nat} (U : Nat → Nat)

theorem tail_diffuse (grow : Growing R) : Diffuse W d (tail pq W d D R U) :=
  Exclusion.diffuse (Attention.diffuse_remaining W d grow)

theorem tail_properties (grow : Growing R) :
    let p := tail pq W d D R U
    Exclusion.pointwise d D U p ∧ Prefixes.rare d U p ∧ LayerBooks.rare d U p ∧
      HistBooks.rare d U p ∧ VolumeBooks.rare d U p :=
  VolumeBooks.conditions (Exclusion.restricts_rest (Attention.diffuse_remaining W d grow))
    (tail_diffuse pq W d D U grow).1

def Controlled (F : Spot.Score m) :=
  ByGroups d F (overdue d) ∧
    Slowly (fun R ↦ Slowly fun U ↦ ByGroups d F (tail pq W d D R U))

theorem controlled_iff (pm : PolyBound m) {F : Spot.Score m}
    (dom : ∀ z k, Spot.Dominated (F z k) (W z k)) :
    Controlled pq W d D F ↔ ByGroups d F (overdue d) ∧
      Slowly (fun R ↦ ByGroups d F (remaining W d R)) :=
  and_congr_right fun _ ↦
    (trim_remaining pm pq dom (VolumeBooks.tests_common pm pq d D)).symm

end FinalTests

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
