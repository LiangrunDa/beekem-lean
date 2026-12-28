module

public import Proofs.BeeKEM.Security.SelectLevelsVolumesIndividual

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

def paid (R : Nat → Nat) (d : Target.Selectors m q) (H J : IntervalBudget) : PublicEvent m :=
  fun z k t ↦ Shapes.needs d z k t →
    TracePlan.CheckedOld (Varying.positive q z) k (d z).2.2.1 t → affordable R d H J z k t

def safe (R : Nat → Nat) (d : Target.Selectors m q) (H J : IntervalBudget) : PublicEvent m :=
  fun z k t ↦ Shapes.needs d z k t → affordable R d H J z k t

def clippedCells (R : Nat → Nat) (d : Target.Selectors m q) (H J : IntervalBudget) : PublicEvent m :=
  fun z k t ↦ Shapes.needs d z k t →
    localCrop (Varying.positive q z) (H.amount z) (J.amount z) k (R z) (d z).2.2.1 t

def paired (R : Nat → Nat) (d : Target.Selectors m q) (r : Nat) (J : IntervalBudget) : PublicEvent m :=
  fun z k t ↦ Shapes.needs d z k t →
    narrow (Varying.positive q z) r (J.amount z) k (R z) (d z).2.2.1 t

def frequent (R : Nat → Nat) (d : Target.Selectors m q) : PublicEvent m :=
  fun z k t ↦ Shapes.needs d z k t →
    Histograms.choice (height q z) (height q z) (2^(R z)) k (d z).2.2.1 t

variable (pm : PolyBound m) (pq : PolyBound q) (H J : IntervalBudget)

theorem between (R : Nat → Nat) (d : Target.Selectors m q) :
    BetweenEvents q (overdue d) ((refs pm pq H (scale pm pq H J)).pending (.full R) d)
      (exceptFor (paid R d H J)) := by
  apply Admission.all_iff.mp
  rintro z k _ _ t ⟨yes,_,hit,wallet,old⟩
  exact near pm pq H _ d (afford pm pq H J d (yes ⟨hit,wallet⟩ old))

theorem paid_sub (R : Nat → Nat) (d : Target.Selectors m q) :
    RealSub q (exceptFor (paid R d H J)) (exceptFor (safe R d H J)) :=
  fun _ _ _ _ _ _ bad yes ↦ bad fun hit _ ↦ yes hit

theorem late_sub (R : Nat → Nat) (d : Target.Selectors m q) :
    RealSub q (overdue d) (exceptFor (safe R d H J)) := by
  intro z k pos _ t run late yes
  have no := (denied_overdue d z k pos t run.log).mpr late
  exact no.2 (Volumes.possible.checked run no.1 (yes ⟨no.1,Participation.denied_not_free no⟩))

theorem crop_sub (R : Nat → Nat) (d : Target.Selectors m q) :
    RealSub q (exceptFor (safe R d H (adapt pq J))) (exceptFor (clippedCells R d H J)) :=
  fun _ _ _ _ _ run bad ok ↦ bad fun need ↦ (ok need).possible run

theorem pair_sub (R : Nat → Nat) (d : Target.Selectors m q) (r : Nat) :
    RealSub q (exceptFor (clippedCells R d (band pq r) J)) (exceptFor (paired R d r J)) :=
  fun _ _ _ _ _ run bad ok ↦ bad fun need ↦ (ok need).localCrop run

theorem two_poly (D : EditBudget q R) : PolyBound (fun z ↦ 2^(R z)) := by
  obtain ⟨a,l,le⟩ := D.mask.poly
  refine ⟨a,l,fun z hz ↦ le_trans ?_ (le z hz)⟩
  unfold Biased.factor
  exact Nat.pow_le_pow_left (by omega) _

def twice (D : EditBudget q R) : IntervalBudget :=
  ⟨_,(PolyBound.const 2).mul (two_poly D),fun _ ↦ by positivity⟩

theorem frequent_sub (D : EditBudget q R) (d : Target.Selectors m q) :
    RealSub q (exceptFor (paired R d 0 (twice D))) (exceptFor (frequent R d)) := by
  intro z k _ _ t run bad ok
  apply bad
  intro need
  obtain ⟨c,hit⟩ := Histograms.choice_top.mp (ok need)
  exact Volumes.narrow_of_sym (Histograms.orbit_symmetric c) run hit le_rfl 0

end VolumeBooks

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
