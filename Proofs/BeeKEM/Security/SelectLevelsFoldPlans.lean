module

public import Proofs.BeeKEM.Security.SelectLevelsFoldCorrectBound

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

open Levels.Online.Adaptive.Ordinal (Guess Chart)
open TracePlan (Ordered InitialClear ExtraClear roster)

structure Plans (m q : Nat → Nat) where
  size : Nat → Nat
  poly : PolyBound size
  entry : ∀ z, Nat → Fin (size z) → Guess (m z) (q z)

namespace Plans

variable (D : Plans m q) (pm : PolyBound m) (pq : PolyBound q)
    (d : Target.Selectors m q) (r a : Nat)

def rules : Rules m q where
  size := D.size
  poly := D.poly
  entry z k w := (D.entry z k w).chart.policy
  read z k w := (D.entry z k w).chart.reader
  fee := ⟨_,Chart.fee_poly pm pq,fun z k _ w ↦ (D.entry z k w).chart.steps⟩

def active : PublicEvent m := fun z k t ↦
  let i := (d z).2.2.1
  let hh := Varying.positive q z
  Screen.Accept k i.val t → InitialClear k i t ∧ ExtraClear hh k i t ∧
    ∃ w, Policy.Affordable (Cuts.total hh k i t) ((D.entry z k w).budget hh k i t) r (z^a+1)

def current : PublicEvent m := fun z k t ↦
  let i := (d z).2.2.1
  Screen.Accept k i.val t → Ordered i t ∧ InitialClear k i t ∧
    ∃ w, Policy.Affordable (Schedule.width k i t) ((D.entry z k w).current k i t) r (z^a+1)

def exactAt : PublicEvent m := fun z k t ↦
  let i := (d z).2.2.1
  Screen.Accept k i.val t → Ordered i t ∧ ∃ w, (D.entry z k w).Exact k i t

theorem active_sub : RealSub q (D.active d r a) ((D.rules pm pq).near d r a) := by
  intro z k _ _ t run yes hit
  obtain ⟨ini,extra,w,cheap⟩ := yes hit
  exact ⟨(run.full_roster hit).mpr ⟨ini,extra⟩,w,
    cheap.close ((D.entry z k w).misses_le _ _ _ _ run hit)⟩

theorem current_sub : RealSub q (D.current d r a) ((D.rules pm pq).near d r a) := by
  intro z k _ _ t run yes hit
  obtain ⟨order,ini,w,cheap⟩ := yes hit
  refine ⟨(run.ordered_full hit order).mpr ini,w,?_⟩
  have eq : Cuts.total (Varying.positive q z) k (d z).2.2.1 t = Schedule.width k (d z).2.2.1 t := by
    rw [Cuts.total,Cuts.initial,Cuts.old,run.ordered_roster hit.2.2 order]
    rfl
  dsimp only
  rw [eq]
  exact cheap.close ((D.entry z k w).current_le run hit order)

theorem exact_sub : RealSub q (D.exactAt d) ((D.rules pm pq).near d 0 0) := by
  intro z k _ _ t run yes hit
  obtain ⟨order,w,ok⟩ := yes hit
  obtain ⟨full,zero⟩ := (D.entry z k w).perfect run hit order ok
  exact ⟨full,w,.inl ((min_le_left ..).trans zero.le)⟩

end Plans

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies
