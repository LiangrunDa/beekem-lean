module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSampleChosen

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

namespace Slice

open Registration

variable {d : Target.Selectors m q} {p : PublicEvent m} {u : Spot.Test m q}
    {R : Rules m q}

def OnCovered (R : Rules m q) (d : Target.Selectors m q)
    (u : Spot.Test m q) (p : PublicEvent m) : Prop :=
  ∀ z k, 1 ≤ k → k ≤ q z+2 → ∀ t, Replay.RealLog (q z) (Varying.positive q z) k t →
    Screen.Accept k (d z).2.2.1.val t → R.covers d z k t →
      ((u.run z k t).value = true ↔ p z k t)

theorem Detects.onCovered (ok : Detects d u p) (R : Rules m q) : OnCovered R d u p :=
  fun z k pos le t run hit _ ↦ ok z k pos le t run hit

theorem full_on (R : Rules m q) (d : Target.Selectors m q) :
    OnCovered R d (Spot.always m q) (clear d) := by
  rintro z k pos _ t run hit ⟨_,cover⟩
  exact iff_of_true rfl ((clear_iff pos run hit).mpr (Cuts.full_of_cover run hit cover))

def captured (R : Rules m q) (d : Target.Selectors m q) (p : PublicEvent m) : PublicEvent m :=
  fun z k t ↦ part d p z k t ∧ R.covers d z k t

def shortfall (R : Rules m q) (d : Target.Selectors m q) (p : PublicEvent m) : PublicEvent m :=
  fun z k t ↦ part d p z k t ∧ ¬ R.covers d z k t

theorem partition (R : Rules m q) (d : Target.Selectors m q) (p : PublicEvent m) (z k : Nat) :
    part d p z k = fun t ↦ captured R d p z k t ∨ shortfall R d p z k t := by
  funext t
  exact propext (by unfold captured shortfall; tauto)

theorem separate_short (R : Rules m q) (d : Target.Selectors m q) (p : PublicEvent m)
    (z k t) (gap : shortfall R d p z k t) : ¬captured R d p z k t :=
  fun both ↦ gap.2 both.2

theorem OnCovered.realizes (ok : OnCovered R d u p) (pm : PolyBound m) (pq : PolyBound q) :
    (R.directory d u pm pq).Realizes d (captured R d p) := by
  intro z k pos le
  obtain ⟨sound,unique,eq⟩ := R.realizes d u pm pq z k pos le
  refine ⟨sound,unique,fun t run ↦ Iff.trans ?_ (eq t run)⟩
  constructor
  · rintro ⟨⟨hit,yes⟩,covered⟩
    exact ⟨hit,(ok z k pos le t run hit covered).mpr yes,covered⟩
  rintro ⟨hit,yes,covered⟩
  exact ⟨⟨hit,(ok z k pos le t run hit covered).mp yes⟩,covered⟩

theorem rest_clear (d : Target.Selectors m q) : RealIff q (rest d (clear d)) (overdue d) := by
  intro z k pos _ t run
  rw [rest,clear,not_not]
  exact and_iff_right_of_imp fun yes ↦ ((Folded.Threshold.overdue_iff d pos run).mp yes).1

end Slice

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies
