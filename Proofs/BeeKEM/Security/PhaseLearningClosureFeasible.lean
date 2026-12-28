module

public import Proofs.BeeKEM.Security.PhaseLearningClosureTransfer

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

variable {C : Plan m q B W} {Y : Fin t → Trace m} {pool : Set (Trace m)}
    {x v : Trace m} {D : Online m q B}

def Solves (C : Plan m q B W) (k : Nat) (pool : Set (Trace m)) (D : Online m q B) : Prop :=
  ∀ v ∈ pool, Positive v (selectMask C D v) ∧ (Game.Accept k true v →
    (early v (selectMask C D v)).OutsideWallet v.log k)

def Feasible (C : Plan m q B W) (k : Nat) (pool : Set (Trace m)) : Prop :=
  ∃ D, Solves C k pool D

theorem Solves.below (good : Solves C k pool D) (legal : ∀ j, Y j ∈ pool) (v : Trace m) :
    Below (early v (selectMask C (model C Y) v)) (early v (selectMask C D v)) := by
  have closed : (data C Y).Closed D := fun j ↦ (good _ (legal j)).1
  constructor
  · intro u hit
    exact ((Labeling.initial_iff (data C Y) (C.group v) u).mp hit).forces closed
  intro s hit
  obtain ⟨pre,tag⟩ := early_row.mp hit
  have req := (Labeling.read_iff (data C Y) (C.group v) s (C.field.cut s v.log)).mp tag
  exact early_row.mpr ⟨pre,req.forces closed⟩

theorem Feasible.valid (ok : Feasible C k pool) (legal : ∀ j, Y j ∈ pool)
    (fit : fitsSample C Y x) (same : Steady q x v) (group : Fixed C)
    (inside : v ∈ pool) (score : Game.Accept k true v) :
    ValidMask (Common.all m) k v (early v (selectMask C (model C Y) v)) := by
  obtain ⟨D,good⟩ := ok
  have sub := good.below legal v
  have pos := move same (group same) fit
  exact ⟨pos.1,pos.2,((good v inside).2 score).down sub.1 sub.2⟩

theorem Feasible.qualifies (ok : Feasible C k pool) (legal : ∀ j, Y j ∈ pool)
    (fit : fitsSample C Y x) (same : Steady q x v) (group : Fixed C)
    (inside : v ∈ pool) (score : Game.Accept k true v) (a : Draw P m q h) :
    (Policy.profile (fun _ ↦ learn P h C Y) a).Qualifies k v := by
  refine ⟨C.group v,?_⟩
  change ValidMask (Common.all m) k v
    (((learn P h C Y).plan (table a)).selected (C.group v) v)
  rw [online]
  exact ok.valid legal fit same group inside score

end Proofs.BeeKEM.Security.Live.Phase.Learning.Teach.Closure
