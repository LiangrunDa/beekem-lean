module

public import Proofs.BeeKEM.Security.SelectLevelsAdjacentThin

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

open Neighborhood (Coord)

structure Quota where
  bias : Nat → Nat
  radius : Nat → Nat
  poly : PolyBound (fun z ↦ Biased.factor (bias z) (radius z))

namespace Quota

def balanced {r : Nat → Nat} (pr : Cover.Logarithmic r) : Quota where
  bias _ := 1
  radius := r
  poly := by
    obtain ⟨c,l,le⟩ := Phase.Learning.BatchFit.Many.Meter.pow_poly (Cover.log_iff.mp pr) 3
    refine ⟨c,l,fun z hz ↦ le_trans ?_ (le z hz)⟩
    dsimp only [Biased.factor]
    rw [← pow_mul,Nat.mul_comm (r z) 3,pow_mul]
    exact Nat.pow_le_pow_left (by decide : 6 ≤ 2^3) (r z)

def atLog {b : Nat → Nat} (pb : PolyBound b) : Quota :=
  ⟨b,logRadius b,(Budgeted.atLog pb).poly⟩

def scale (D : Quota) (c : Nat) : Quota where
  bias := D.bias
  radius z := D.radius z * c
  poly := by
    simpa only [Biased.factor,pow_mul] using Phase.Learning.BatchFit.Many.Meter.pow_poly D.poly c

variable (D : Quota) (m q : Nat → Nat)

def width (z : Nat) :=
  Biased.width (Fintype.card (Coord (m z) (q z))) (D.bias z) (D.radius z)

noncomputable def array (z : Nat) : CoveringArray.Table (Coord (m z) (q z)) (D.width m q z) :=
  Classical.choose (Biased.exists_table _ (D.bias z) (D.radius z))

theorem covers (z : Nat) : Biased.Covers (D.bias z) (D.radius z) (D.array m q z) :=
  Classical.choose_spec (Biased.exists_table _ (D.bias z) (D.radius z))

variable {m q}

theorem width_poly (D : Quota) (pm : PolyBound m) (pq : PolyBound q) :
    PolyBound (D.width m q) := by
  have pc : PolyBound (fun z ↦ Fintype.card (Coord (m z) (q z))) := by
    simp only [Coord,User,Slot,Fintype.card_sum,Fintype.card_fin]
    exact (pm.add (PolyBound.const 1)).add (pq.add (PolyBound.const 1))
  exact D.poly.mul (((PolyBound.const 2).mul pc).add (PolyBound.const 1))

noncomputable def refs (D : Quota) (pm : PolyBound m) (pq : PolyBound q) : References m q where
  width z := 4+(height q z+1) + height q z * (D.width m q z + D.width m q z)
  poly := (strataRef m pq).poly.add ((poly_height pq).mul
    ((D.width_poly pm pq).add (D.width_poly pm pq)))
  table z _ := Adjacent.catalog (Varying.positive q z) (D.array m q z)

end Quota

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
