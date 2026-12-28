module

public import Proofs.BeeKEM.Security.SelectLevelsFoldReachAll
public import Proofs.BeeKEM.Security.SelectLevelsPinnedAll

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies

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

open Levels.Online.Adaptive (Policy Encoder Reader)

variable {N : Nat → Nat}

open Registration
open Varying (poly_height)

namespace Rules

variable (B : Rules m q) (pm : PolyBound m) (pq : PolyBound q)
    (d : Target.Selectors m q)

def gate (pm : PolyBound m) (pq : PolyBound q) (d : Target.Selectors m q) (B : Rules m q) : Spot.Test m q where
  run z k t :=
    let data := Adaptive.table (B.entry z k) t (B.read z k)
    let found := Fold.find (Varying.positive q z) k (d z).2.2.1 t data.value
    ⟨found.value.isSome,data.steps + found.steps + 3⟩
  cheap := by
    obtain ⟨u,pu,fee⟩ := B.fee
    have slot := (pu.add ((pm.add pq).add (PolyBound.const 6))).add (PolyBound.const 3)
    have tab := (B.poly.mul slot).add (PolyBound.const 2)
    have sel := Fold.find_poly pm pq (poly_height pq) B.poly
    refine ⟨_,(tab.add sel).add (PolyBound.const 3),?_⟩
    intro z k pos t len views
    apply Nat.add_le_add_right _ 3
    exact Nat.add_le_add (Cost.Path.table_steps fun j ↦
      Nat.add_le_add_right (fee z k pos j t len views) _) (Fold.find_steps _ _ _ _ _ len views)

theorem detects : Slice.Detects d (B.gate pm pq d) (B.covers d) := by
  intro z k _ _ t run hit
  simp only [gate,Adaptive.table_value]
  exact Fold.find_iff _ _ _ _ _ run hit

end Rules

namespace Reach

open FinalTests (both negate overdueTest)

variable (pm : PolyBound m) (pq : PolyBound q) (d : Target.Selectors m q) (B : Rules m q)

def basis : Spot.Test m q :=
  both (Slice.marks pq d) (negate (overdueTest pm pq d))

def remainder : Spot.Test m q := both (basis pm pq d) (negate (B.gate pm pq d))

theorem basis_iff : RealIff q (FinalTests.event (basis pm pq d)) (event d) := by
  intro z k pos le t run
  rw [basis,(Slice.detect_clear pm pq d).real pq z k pos le t run]
  exact ⟨fun yes ↦ ⟨pos,le,run,yes.2,yes.1⟩,fun yes ↦ ⟨yes.2.2.2.2,yes.2.2.2.1⟩⟩

theorem remainder_iff :
    RealIff q (FinalTests.event (remainder pm pq d B)) (B.gap d (Slice.clear d)) := by
  intro z k pos le t run
  have eq : FinalTests.event (remainder pm pq d B) z k t ↔
      FinalTests.event (basis pm pq d) z k t ∧ ((negate (B.gate pm pq d)).run z k t).value = true := by
    simp only [remainder,FinalTests.event,EndFilter.scored,both,Cost.Tick.both_true,and_assoc]
  rw [eq,basis_iff pm pq d z k pos le t run]
  exact and_congr_right fun yes ↦
    (B.detects pm pq d).not z k pos le t run yes.2.2.2.2

end Reach

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies
