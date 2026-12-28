module

public import Proofs.BeeKEM.Security.SelectLevelsHistogramsCost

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

namespace HistBooks

open Histograms (pool choice fits bill)
open Attention (noEdit)
open Prefixes (onEligible)

variable {d : Target.Selectors m q} {p : PublicEvent m} {z k : Nat}
    {t : Transcript (User (m z))}

open Phase.Learning.BatchFit.Many.Meter (pow_poly)

def scale (pq : PolyBound q) (J : IntervalBudget) : IntervalBudget :=
  ⟨fun z ↦ (height q z+1)*(q z+2)*J.amount z,
    (((poly_height pq).add (PolyBound.const 1)).mul (pq.add (PolyBound.const 2))).mul J.poly,
    fun z ↦ Nat.mul_pos (by positivity) (J.pos z)⟩

def fixed (pm : PolyBound m) (pq : PolyBound q) (a r : Nat) (J : IntervalBudget) :
    IntervalBudget :=
  ⟨fun z ↦ Histograms.price (m z) (q z) (height q z) a r * J.amount z,
    (((pow_poly (pm.add (PolyBound.const 2)) 2).mul
      (pow_poly (pq.add (PolyBound.const 2)) (a+1))).mul
      (pow_poly ((pq.add (PolyBound.const 1)).mul ((poly_height pq).add (PolyBound.const 1))) r)).mul
        J.poly,fun z ↦ Nat.mul_pos (Histograms.price_pos ..) (J.pos z)⟩

def present (d : Target.Selectors m q) (J : IntervalBudget) : PublicEvent m :=
  fun z k t ↦ Density.Dense (pool (m z) (q z) (height q z)) (J.amount z) k 0 (d z).2.2.1 t

def affordable (d : Target.Selectors m q) (J : IntervalBudget) : PublicEvent m :=
  fun z k t ↦ fits (Varying.positive q z) k (J.amount z) (d z).2.2.1 t

variable (pm : PolyBound m) (pq : PolyBound q) (J : IntervalBudget)

noncomputable def refs (pm : PolyBound m) (pq : PolyBound q) (J : IntervalBudget) :
    References m q :=
  ⟨_,J.poly.mul (Admission.length_poly pm pq (poly_height pq)),fun z _ a ↦
    pool (m z) (q z) (height q z) ((Density.exists_directory (pool (m z) (q z) (height q z))
      _ (J.pos z)).choose a)⟩

theorem near (d : Target.Selectors m q) (yes : present d J z k t) :
    Replay.Nearby.Near ((refs pm pq J).table z k) k 0 (d z).2.2.1 t :=
  (Density.exists_directory (pool (m z) (q z) (height q z))
    _ (J.pos z)).choose_spec _ _ _ _ yes

include pm pq in
theorem common (d : Target.Selectors m q) : Admission.Common d (present d J) := by
  apply (Admission.common_iff pm pq).mpr
  exact ⟨refs pm pq J,fun _ _ _ _ _ need ↦
    (Attention.covered_iff (C := refs pm pq J) (d := d) need.2.1).mp
      (near pm pq J d need.1)⟩

theorem afford (d : Target.Selectors m q) (run : Replay.RealLog (q z) (Varying.positive q z) k t)
    (ok : affordable d J z k t) : present d (scale pq J) z k t := Histograms.dense run ok

end HistBooks

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
