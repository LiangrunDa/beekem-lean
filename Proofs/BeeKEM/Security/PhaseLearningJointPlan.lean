module

public import Proofs.BeeKEM.Security.PhaseLearningClosureCount
public import Proofs.BeeKEM.Security.PhaseLearningLaw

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

abbrev Pair (m : Nat) := Bool → Trace m

def run (k : Nat) (G : Data (User m) (Draw P m q h) P n)
    (f : Transform (Draw P m q h) n) (A : Derived.Tagged P n m q)
    (ω : Coins (Draw P m q h) (Bits n)) : Pair m :=
  fun b ↦ Public.visible ((G.derived f).game.run (A (Derived.tags ω.1)) k (fun _ ↦ b) ω)

def screen (k : Nat) (v : Trace m) := if verdict k v then v else {v with log := []}

def combine (k : Nat) (Y : Fin t → Pair m) (r : Fin (t*2)) : Trace m :=
  let z : Fin t × Fin 2 := finProdFinEquiv.symm r
  screen k (Y z.1 (z.2 == 1))

def learn (P : Suite) (h : Nat) (C : Teach.Plan m q B W) (k : Nat)
    (Y : Fin t → Pair m) : Policy P m q h B where
  pos := C.pos
  slice := throughRow
  causal := Pack.causal_through
  use := Common.all m
  initial i u _ := (data C (combine k Y)).train.online.initial i u
  read i s _ _ xs := (data C (combine k Y)).train.online.read i s
    (Feature.key m (C.field.get s xs))

variable (C : Teach.Plan m q B W) (k : Nat) (Y : Fin t → Pair m)

theorem online (v : Trace m) (x : Draw P m q h) :
    ((learn P h C k Y).plan (table x)).selected (C.group v) v =
      selectMask C (model C (combine k Y)) v := by
  unfold learn model
  rw [Labeling.train_eq]
  rfl

theorem pair_mem (j : Fin t) (b : Bool) :
    ∃ r, combine k Y r = screen k (Y j b) := by
  refine ⟨finProdFinEquiv (j,if b then (1 : Fin 2) else (0 : Fin 2)),?_⟩
  simp only [combine,Equiv.symm_apply_apply]
  cases b <;> rfl

theorem screen_eq {v : Trace m} (ok : Game.Accept k true v) :
    screen k v = v := by
  have yes : verdict k v = true := by
    simpa only [Game.Accept,verdict,Bool.and_eq_true,Cost.check_iff] using ok
  simp only [screen,yes,↓reduceIte]

end Proofs.BeeKEM.Security.Live.Phase.Learning.Joint
