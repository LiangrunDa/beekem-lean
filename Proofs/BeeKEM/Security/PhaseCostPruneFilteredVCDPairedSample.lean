module

public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredVCDPaired

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Paired

open Wide Wide.Select Wide.Select.Common
open HeldOut (Trace)
open Pack (Feature)
open MeasureTheory IdealSecret SingleChallenge
open Batch.Path (Sources)
open Lottery.Retry (mean mean_const)
open Phase.Auto (Cuts)
open Residual (Amount magnitude)
open Oracle.RandomBits (SameTraining)

open Ordinary (Pairs Flags observation runs)
open Lottery.AddressSampler (finite)
open Pack.Keyed (Policy)
open Pack (Online)
open ByKey (Audit)

open Joint (Pair)

variable {P : Suite} {m q h n B W w k a : Nat}

theorem sample_bound [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
    {G : Data (User m) (Draw P m q h) P n}
    {f : Transform (Draw P m q h) n} {A : Derived.Tagged P n m q} {S : Sources P Unit}
    (C : Plan m q B W) {Y : Fin w → Pair m} (pw : 0 < w) (pa : 0 < a)
    (lawful : Matched (law (draws S m q h) (uniform n)) (Joint.run k G f A) Y) (r : Nat)
    (F : Fin (w^(a*(Teach.capacity m q (B+1) W+r))) → Bool)
    (good : ∀ s, F s = false → Filtered.Trained C k (Joint.combine k (list Y s))) :
    let t := a * (Teach.capacity m q (B+1) W+r)
    mean (fun s : Fin (w^t) ↦
      |Joint.balance k G f A S (Policy.profile (fun _ ↦ Prune.train k (Filtered.plan C) Y pw t s.val)) -
        outside k G f A S|) ≤ Tally.portion F + 1 / (2:ℝ)^r + 1 / (a:ℝ) := by
  intro t
  rw [Panel.mean_iff F]
  refine (Common.Sample.mean_le (fun s ↦ Filtered.balance_bound pw s)).trans ?_
  refine generalize pw pa (code_size m q (B+1) W).le lawful (Filtered.reject C.field k) r
    (fun s ↦ Prune.code (Filtered.plan C) k (list Y s)) _
    (fun s ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _) ?_
  intro s j no
  apply le_of_eq
  symm
  apply Set.indicator_of_mem
  apply Bool.eq_true_of_not_eq_false
  intro ok
  exact Filtered.passes C k (good s ok) j no

section Stage

variable {M Q : Nat → Nat} {i d z : Nat} (G : Data (User (M z)) (Draw P (M z) (Q z) h) P n)
    (f : Transform (Draw P (M z) (Q z) h) n) (A : Derived.Tagged P n (M z) (Q z))
    (lim : ∀ x, Game.QueryBound (A x) (Q z+1))
    (J : Partition (Q z+1) 1) (u : Seed n 1 (Q z+1))

include lim

theorem staged (k : Nat) (Y : Fin (length M Q i d z) → Coins (Draw P (M z) (Q z) h) (Bits n))
    (ok : fail (Q z) (cap (Q z+1) k) (budget i z)
      (Joint.run (cap (Q z+1) k) G f A ∘ Y) = false) :
    Filtered.Trained (choice M Q i d z k) k
      (Joint.combine k (Joint.run k G f (fun x ↦ stage J k u (A x)) ∘ Y)) := by
  apply steady M Q i d z k ok
  intro j
  refine (Filtered.eligible_iff (Cap.run_length J k u G f lim (Y j))).mpr ?_
  rw [Cap.run_eq J k u G f lim,Ordinary.eligible _ G f A lim J u]
  exact included _ _ _ j

end Stage

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Paired
