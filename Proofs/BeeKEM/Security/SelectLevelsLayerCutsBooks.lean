module

public import Proofs.BeeKEM.Security.SelectLevelsLayerCutsReplace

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

namespace LayerBooks

open LayerCuts (seed rate fits charge excess invariant)
open Attention (noEdit)
open Prefixes (onEligible)

variable {d : Target.Selectors m q} {p : PublicEvent m} {z k : Nat}
    {t : Transcript (User (m z))}

theorem power_poly (pq : PolyBound q) : PolyBound (fun z ↦ 6^(height q z+1)) := by
  have log : PolyBound (fun z ↦ 2^(height q z+1)) := by
    obtain ⟨c,l,ok⟩ := ((PolyBound.const 2).mul
      (pq.add (PolyBound.const 1))).mul (PolyBound.const 4)
    refine ⟨c,l,fun z hz ↦ le_trans ?_ (ok z hz)⟩
    change 2^(Nat.clog 2 (q z+2)+1+1) ≤ 2*(q z+1)*4
    rw [pow_succ,pow_succ,mul_assoc _ 2 2]
    exact Nat.mul_le_mul_right 4 (Replay.Ranked.leaves_bounds (q z)).2
  obtain ⟨c,l,ok⟩ := Phase.Learning.BatchFit.Many.Meter.pow_poly log 3
  refine ⟨c,l,fun z hz ↦ le_trans ?_ (ok z hz)⟩
  change 6^(height q z+1) ≤ (2^(height q z+1))^3
  rw [← pow_mul,Nat.mul_comm _ 3,pow_mul]
  exact Nat.pow_le_pow_left (by decide) _

def scale (pq : PolyBound q) (J : IntervalBudget) : IntervalBudget :=
  ⟨fun z ↦ rate (height q z) (J.amount z),
    (power_poly pq).mul (Phase.Learning.BatchFit.Many.Meter.pow_poly J.poly 2),
    fun z ↦ Nat.mul_pos (by positivity) (pow_pos (J.pos z) _)⟩

def present (d : Target.Selectors m q) (J : IntervalBudget) : PublicEvent m :=
  fun z k t ↦ Density.Dense (seed (h := height q z)) (J.amount z) k 0 (d z).2.2.1 t

def affordable (d : Target.Selectors m q) (J : IntervalBudget) : PublicEvent m :=
  fun z k t ↦ fits (height q z) k (J.amount z) (d z).2.2.1 t

variable (pm : PolyBound m) (pq : PolyBound q) (J : IntervalBudget)

noncomputable def refs (pm : PolyBound m) (pq : PolyBound q) (J : IntervalBudget) :
    References m q :=
  ⟨_,J.poly.mul (Admission.length_poly pm pq (poly_height pq)),fun z _ a ↦
    seed ((Density.exists_directory (seed (m := m z) (q := q z) (h := height q z))
      _ (J.pos z)).choose a)⟩

theorem near (d : Target.Selectors m q) (yes : present d J z k t) :
    Replay.Nearby.Near ((refs pm pq J).table z k) k 0 (d z).2.2.1 t :=
  (Density.exists_directory (seed (m := m z) (q := q z) (h := height q z))
    _ (J.pos z)).choose_spec _ _ _ _ yes

include pm pq in
theorem common (d : Target.Selectors m q) : Admission.Common d (present d J) := by
  apply (Admission.common_iff pm pq).mpr
  exact ⟨refs pm pq J,fun _ _ _ _ _ need ↦
    (Attention.covered_iff (C := refs pm pq J) (d := d) need.2.1).mp
      (near pm pq J d need.1)⟩

theorem afford (d : Target.Selectors m q) (ok : affordable d J z k t) :
    present d (scale pq J) z k t := LayerCuts.dense ok

end LayerBooks

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
