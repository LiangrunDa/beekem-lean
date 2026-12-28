module

public import Proofs.BeeKEM.Security.PhaseLearningClosureCount

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.Teach.Closure

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Lottery.Retry (mean mean_const hits misses failed)

open Pack (Feature Labeling Online throughRow)
open Pack.Labeling (Location)
open Pack.Keyed (Policy)
open HeldOut (Trace)

variable {P : Suite} {m q B W h t w k : Nat}

variable {C : Plan m q B W} {x v : Trace m} {D : Online m q B}

def Fixed (C : Plan m q B W) : Prop :=
  ∀ ⦃x v⦄, Steady q x v → C.group x = C.group v

theorem fixed_of_stable (stable : C.Stable) : Fixed C :=
  fun _ _ h ↦ (stable h).2

theorem early_row {v : Trace m} {M : Mask m q} {s : Wide.Slot q} :
    (early v M).row s = true ↔ Quiet v s ∧ M.row s = true := by
  simp only [early,Quiet,Bool.and_eq_true,beq_iff_eq]

theorem same_row (same : Steady q x v) (group : C.group x = C.group v)
    {s : Wide.Slot q} (pre : Quiet v s) :
    (selectMask C D x).row s = (selectMask C D v).row s := by
  change D.read (C.group x) s (C.field.cut s x.log) =
    D.read (C.group v) s (C.field.cut s v.log)
  rw [group, Feature.cut, Feature.cut, same.through_of_no (.inr pre)]

theorem move (same : Steady q x v) (group : C.group x = C.group v)
    (fit : Positive x (selectMask C D x)) :
    Positive v (early v (selectMask C D v)) := by
  constructor
  · intro s target
    have prior := same.symm.before _ target
    apply early_row.mpr
    rw [← same_row same group prior]
    exact ⟨prior,fit.1 s ((same.needed s).mpr target)⟩
  intro s yes
  obtain ⟨quiet,on⟩ := early_row.mp yes
  rw [← same_row same group quiet] at on
  obtain ⟨leaf,row⟩ := fit.2 s on
  constructor
  · intro a edge
    change D.initial (C.group v) a = true
    rw [← group]
    exact leaf _ ((same.initial_iff (.inr quiet)).mpr edge)
  intro j edge
  have before := same.symm.paired.earlier quiet edge.lt.le
  apply early_row.mpr
  rw [← same_row same group before]
  exact ⟨before,row _ ((same.row_iff (.inr quiet)).mpr edge)⟩

end Proofs.BeeKEM.Security.Live.Phase.Learning.Teach.Closure
