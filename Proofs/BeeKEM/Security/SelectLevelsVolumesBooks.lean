module

public import Proofs.BeeKEM.Security.SelectLevelsVolumesPairs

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

namespace VolumeBooks

open Volumes (pool possible localCrop narrow)
open Phase.Learning.BatchFit.Many.Meter (pow_poly)
open Prefixes (onEligible)

variable {R : Nat → Nat} {d : Target.Selectors m q} {p : PublicEvent m} {z k : Nat}
    {t : Transcript (User (m z))}

theorem overhead (pq : PolyBound q) : PolyBound (fun z ↦ 2^(height q z+1)) := by
  obtain ⟨c,l,ok⟩ := LayerBooks.power_poly pq
  exact ⟨c,l,fun z hz ↦ le_trans (Nat.pow_le_pow_left (by decide : 2 ≤ 6) _) (ok z hz)⟩

def scale (pm : PolyBound m) (pq : PolyBound q) (H J : IntervalBudget) : IntervalBudget :=
  ⟨fun z ↦ Volumes.rate (m z) (height q z) (H.amount z) * J.amount z,
    (((pow_poly (pm.add (PolyBound.const 2)) 2).mul
      ((overhead pq).mul (pow_poly H.poly 2))).add (PolyBound.const 1)).mul J.poly,
    fun z ↦ Nat.mul_pos (Nat.succ_pos _) (J.pos z)⟩

def adapt (pq : PolyBound q) (J : IntervalBudget) : IntervalBudget :=
  ⟨fun z ↦ (height q z+1)^2 * J.amount z,
    (pow_poly ((poly_height pq).add (PolyBound.const 1)) 2).mul J.poly,
    fun z ↦ Nat.mul_pos (by positivity) (J.pos z)⟩

def band (pq : PolyBound q) (r : Nat) : IntervalBudget :=
  ⟨_,pow_poly (pq.add (PolyBound.const 2)) (r+1),fun _ ↦ Nat.pow_pos (Nat.succ_pos _)⟩

def present (R : Nat → Nat) (d : Target.Selectors m q) (H J : IntervalBudget) : PublicEvent m :=
  fun z k t ↦ Density.Dense (pool (m z) (q z) (height q z) (H.amount z))
    (J.amount z) k (R z) (d z).2.2.1 t

def affordable (R : Nat → Nat) (d : Target.Selectors m q) (H J : IntervalBudget) : PublicEvent m :=
  fun z k t ↦ possible (height q z) (H.amount z) (J.amount z) k (R z) (d z).2.2.1 t

variable (pm : PolyBound m) (pq : PolyBound q) (H J : IntervalBudget)

noncomputable def refs (pm : PolyBound m) (pq : PolyBound q) (H J : IntervalBudget) :
    References m q :=
  ⟨_,J.poly.mul (Admission.length_poly pm pq (poly_height pq)),fun z _ a ↦
    let g := pool (m z) (q z) (height q z) (H.amount z)
    g ((Density.exists_directory g _ (J.pos z)).choose a)⟩

theorem near (d : Target.Selectors m q) (yes : present R d H J z k t) :
    Replay.Nearby.Near ((refs pm pq H J).table z k) k (R z) (d z).2.2.1 t :=
  (Density.exists_directory (pool (m z) (q z) (height q z) (H.amount z))
    _ (J.pos z)).choose_spec _ _ _ _ yes

theorem afford (d : Target.Selectors m q) (ok : affordable R d H J z k t) :
    present R d H (scale pm pq H J) z k t := Volumes.dense ok

include pm pq in
theorem common (D : EditBudget q R) (d : Target.Selectors m q) :
    Admission.Common d (affordable R d H J) := by
  apply (Admission.paid_iff pm pq D).mpr
  exact ⟨refs pm pq H (scale pm pq H J),fun _ _ _ _ _ need ↦
    near pm pq H _ d (afford pm pq H J d need.1)⟩

end VolumeBooks

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
