module

public import Proofs.BeeKEM.Security.PhaseLearningPruneRemainder

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Tally

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Lottery.Retry (mean mean_const hits misses failed)

open Pack (Profile Feature Online)
open HeldOut (Trace)
open Pack.Keyed (Policy)
variable {P : Suite} {m q h n B W w t k : Nat}
variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable (k : Nat) (G : Data (User m) (Draw P m q h) P n)
    (f : Transform (Draw P m q h) n) (A : Derived.Tagged P n m q)
    (S : Sources P Unit)

local notation "ν" => law (draws S m q h) (uniform n)
local notation "τ" => Joint.run k G f A
local notation "Ω" => Coins (Draw P m q h) (Bits n)

open Joint (Pair)

variable (C : Plan m q B W) (Y : Fin w → Pair m)

def mark (k : Nat) (F : Feature m q W) (D : Online m q B) (v : Trace m) : Bool :=
  verdict k v && !(List.finRange B).any fun i ↦
    fits (Common.all m) k v (Traffic.Guard.guarded D F i v)

theorem mark_iff (k : Nat) (F : Feature m q W) (D : Online m q B) (v : Trace m) :
    mark k F D v = true ↔ Game.Accept k true v ∧
      ¬∃ i, ValidMask (Common.all m) k v (Traffic.Guard.guarded D F i v) := by
  have ok : verdict k v = true ↔ Game.Accept k true v := by
    simp only [Game.Accept,verdict,Bool.and_eq_true,Cost.check_iff]
  rw [mark,Bool.and_eq_true, ok,Bool.not_eq_true']
  simp only [← Bool.not_eq_true,List.any_eq_true,List.mem_finRange,true_and,Common.fits_iff]

def vote (pos : 0 < w) (t i : Nat) (b : Bool) (j : Fin w) : Bool :=
  let D := (data C k fun l ↦ Y (select pos t i l)).unionTable
  mark k C.field D (Y j b)

theorem exact_rate (lawful : Matched ν τ Y) (pos : 0 < w) (t i : Nat) (b : Bool) :
    (ν).real (Joint.omitted k G f A
      (Policy.profile (fun _ ↦ Prune.train k C Y pos t i)) b) =
      rate (vote k C Y pos t i b) := by
  let D := (data C k fun l ↦ Y (select pos t i l)).unionTable
  let E : Set (Pair m) := {v | mark k C.field D (v b) = true}
  have eq : Joint.omitted k G f A (Policy.profile (fun _ ↦ Prune.train k C Y pos t i)) b =
      τ ⁻¹' E := by
    ext ω
    exact (mark_iff k C.field D (τ ω b)).symm
  rw [eq,lawful E]
  exact rate_eq _

theorem exact_balance (lawful : Matched ν τ Y) (pos : 0 < w) (t i : Nat) :
    Joint.balance k G f A S (Policy.profile (fun _ ↦ Prune.train k C Y pos t i)) =
      diff (fun b ↦ rate (vote k C Y pos t i b)) := by
  unfold Joint.balance
  exact congrArg diff (funext (exact_rate k G f A S C Y lawful pos t i))

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Tally
