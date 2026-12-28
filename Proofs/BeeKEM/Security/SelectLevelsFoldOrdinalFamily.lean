module

public import Proofs.BeeKEM.Security.SelectLevelsFoldOrdinalCharge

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

def charts (pm : PolyBound m) (pq : PolyBound q)
    (C : ∀ z, Nat → Chart (m z) (q z)) : Predictor m q where
  entry z k := (C z k).policy
  read z k := (C z k).reader
  fee := ⟨_,Chart.fee_poly pm pq,fun z k _ ↦ (C z k).steps⟩

structure Schedule (m q : Nat → Nat) where
  plan : ∀ z, Nat → Guess (m z) (q z)

namespace Schedule

variable (D : Schedule m q) (pm : PolyBound m) (pq : PolyBound q)
    (d : Target.Selectors m q) (r a : Nat)

def predictor := charts pm pq fun z k ↦ (D.plan z k).chart

def active : PublicEvent m := fun z k t ↦
  let i := (d z).2.2.1
  let pos := Varying.positive q z
  Screen.Accept k i.val t →
    InitialClear k i t ∧ ExtraClear pos k i t ∧
      Policy.Affordable (Cuts.total pos k i t) ((D.plan z k).budget pos k i t) r (z^a+1)

def width {m q : Nat} (k : Nat) (i : Slot q) (t : Transcript (User m)) :=
  ((roster i t).toLeft.card + (LeafChoice.blocked k t).card) +
  (((roster i t).toRight.erase i).card + (Cuts.held k i t).card)

def current : PublicEvent m := fun z k t ↦
  let i := (d z).2.2.1
  Screen.Accept k i.val t →
    Ordered i t ∧ InitialClear k i t ∧
      Policy.Affordable (width k i t) ((D.plan z k).current k i t) r (z^a+1)

def exactAt : PublicEvent m := fun z k t ↦
  let i := (d z).2.2.1
  Screen.Accept k i.val t → Ordered i t ∧ (D.plan z k).Exact k i t

theorem active_sub : RealSub q (D.active d r a) ((D.predictor pm pq).close d r a) := by
  intro z k _ _ t run yes hit
  obtain ⟨ini,extra,cheap⟩ := yes hit
  exact ⟨(run.full_roster hit).mpr ⟨ini,extra⟩,
    cheap.close ((D.plan z k).misses_le _ _ _ _ run hit)⟩

theorem current_sub : RealSub q (D.current d r a) (D.active d r a) := by
  intro z k _ _ t run yes hit
  obtain ⟨order,ini,cheap⟩ := yes hit
  refine ⟨ini,TracePlan.extra_clear_empty (run.ordered_extra hit.2.2 order),?_⟩
  rw [(D.plan z k).budget_current run hit order,Cuts.total,Cuts.initial,Cuts.old,
    run.ordered_roster hit.2.2 order]
  exact cheap

theorem exact_sub : RealSub q (D.exactAt d) (D.current d r a) := by
  intro z k _ _ t _ yes hit
  obtain ⟨order,ok⟩ := yes hit
  exact ⟨order,(D.plan z k).clear _ _ _ ok,
    .inl (((D.plan z k).exact_iff _ _ _).mp ok ▸ Nat.zero_le _)⟩

end Schedule

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies
