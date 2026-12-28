module

public import Proofs.BeeKEM.Security.PhaseLearningJointCount

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.Joint

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Lottery.Retry (mean mean_const hits misses failed)

open Pack (Feature Labeling Online throughRow)
open Pack.Labeling (Location)
open Pack.Keyed (Policy)
open HeldOut (Trace)

variable {P : Suite} {m q B W h t w k n : Nat}
open Teach.Closure (selectMask data model fitsSample)

variable {C : Teach.Plan m q B W} {Y : Fin t → Pair m} {v : Pair m}
    {pool : Set (Trace m)} {D : Online m q B}

def Covers (C : Teach.Plan m q B W) (k : Nat) (pool : Set (Trace m))
    (D : Online m q B) : Prop :=
  ∀ u ∈ pool, ValidMask (Common.all m) k u (selectMask C D u)

def Feasible (C : Teach.Plan m q B W) (k : Nat) (pool : Set (Trace m)) : Prop :=
  ∃ D, Covers C k pool D

theorem empty_valid {u : Trace m} (no : u.log = []) (M : Mask m q) :
    ValidMask (Common.all m) k u M := by
  simp [ValidMask,Targets,Mask.Rostered,RosterInitial,RequiresInitial,RosterRow,
    Mask.OutsideWallet,no]

theorem Covers.clean (witness : Covers C k pool D) (u : Trace m)
    (valid : Game.Accept k true u → u ∈ pool) :
    ValidMask (Common.all m) k (screen k u) (selectMask C D (screen k u)) := by
  by_cases yes : Game.Accept k true u
  · rw [screen_eq _ yes]
    exact witness u (valid yes)
  apply empty_valid
  have miss : verdict k u ≠ true := by
    simpa only [Ne,Game.Accept,verdict,Bool.and_eq_true,Cost.check_iff] using yes
  rw [screen,ite_eq_right miss]

theorem Covers.training (witness : Covers C k pool D)
    (clean : ∀ j, Eligible k pool (Y j)) :
    (data C (combine k Y)).Covers D k :=
  fun _ ↦ witness.clean _ (clean _ _)

theorem Covers.below (witness : Covers C k pool D)
    (clean : ∀ j, Eligible k pool (Y j)) (u : Trace m) :
    Teach.Below (selectMask C (model C (combine k Y)) u) (selectMask C D u) := by
  have closed := (witness.training clean).closed
  let S := data C (combine k Y)
  exact ⟨fun a h ↦ ((S.initial_iff (C.group u) a).mp h).forces closed,
    fun s h ↦ ((S.read_iff (C.group u) s (C.field.cut s u.log)).mp h).forces closed⟩

theorem Feasible.qualifies (ok : Feasible C k pool) (clean : ∀ j, Eligible k pool (Y j))
    (pass : CheckedFit C k pool Y v) (inlier : Eligible k pool v)
    (b : Bool) (win : Game.Accept k true (v b)) (x : Draw P m q h) :
    (Policy.profile (fun _ ↦ learn P h C k Y) x).Qualifies k (v b) := by
  have positive := pass clean inlier b
  rw [screen_eq _ win] at positive
  obtain ⟨D,cover⟩ := ok
  have sub := cover.below clean (v b)
  refine ⟨C.group (v b),?_⟩
  change ValidMask (Common.all m) k (v b)
    (((learn P h C k Y).plan (table x)).selected (C.group (v b)) (v b))
  rw [online]
  exact ⟨positive.1,positive.2,(cover _ (inlier b win)).2.2.down sub.1 sub.2⟩

end Proofs.BeeKEM.Security.Live.Phase.Learning.Joint
