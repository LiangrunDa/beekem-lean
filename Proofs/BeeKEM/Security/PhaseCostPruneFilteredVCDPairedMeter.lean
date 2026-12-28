module

public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredVCDPairedGrowth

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

namespace Meter

open Cost (Tick ViewBound)
open Cost.Path (table_value table_steps)
open Learning.Meter (TraceCode)
open Wide.Select.Meter.Log (fillBound fill_poly)
open Joint.Meter (Sized)
open Compile (Checker)
open Filtered.Meter (mark mark_value mark_steps checkCost)

variable {P : Suite} {m q h t n : Nat}

theorem retained (k : Nat) (G : Data (User m) (Draw P m q h) P n)
    (f : Transform (Draw P m q h) n) (A : Derived.Tagged P n m q)
    (lim : ∀ x, Game.QueryBound (A x) (q+1)) (J : Partition (q+1) 1)
    (u : Seed n 1 (q+1)) (ω : Coins (Draw P m q h) (Bits n)) (b : Bool) :
    retain q k (Joint.run k G f (fun x ↦ stage J k u (A x)) ω b) =
      retain q k (Joint.run k G f A ω b) := by
  have eq : Game.Accept k true (Joint.run k G f (fun x ↦ stage J k u (A x)) ω b) ↔
      Game.Accept k true (Joint.run k G f A ω b) :=
    (Sampling.Home.whole G f (lim _) k J u ω b).score
  by_cases h : Game.Accept k true (Joint.run k G f A ω b)
  · exact congrArg _ (Sampling.Home.agree_score G f (lim _) k J u ω b h)
  exact (discarded q k (fun yes ↦ h (eq.mp yes.1))).trans
    (discarded q k (fun yes ↦ h yes.1)).symm

def screen (q k : Nat) (Y : Fin t → Joint.Pair m) : Tick (Fin (t*2) → Trace m) :=
  Cost.Path.table fun r ↦
    let z : Fin t × Fin 2 := finProdFinEquiv.symm r
    let v := Y z.1 (z.2 == 1)
    let a := (Checker.score m k).run v
    let b := mark q k v
    ⟨if a.value && b.value.1 then v else silent m,a.steps+b.steps+10⟩

theorem screen_value (q k : Nat) (Y : Fin t → Joint.Pair m) :
    (screen q k Y).value = batch q k Y := by
  simp only [screen,table_value,Checker.correct,mark_value]
  rfl

def filterCost (m q t : Nat) :=
  fillBound (t*2) (Cost.checkBound (q+1) (q+1)+2+checkCost m q+10)

theorem filter_poly {m q t : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q) (pt : PolyBound t) :
    PolyBound (fun z ↦ filterCost (m z) (q z) (t z)) := by
  let n := pq.add (PolyBound.const 1)
  let cb := (((Learning.Meter.close_poly pm pq n).add
    (Wide.Select.Meter.Log.extract_poly n)).add (Lottery.Audit.wallet_poly pq n)).add
      (PolyBound.const 6)
  exact fill_poly (pt.mul (PolyBound.const 2))
    ((((Cost.check_poly n n).add (PolyBound.const 2)).add cb).add (PolyBound.const 10))

theorem screen_steps (k : Nat) {Y : Fin t → Joint.Pair m} (len : ∀ i, Sized q (Y i)) :
    (screen q k Y).steps ≤ filterCost m q t := by
  apply table_steps
  intro j
  apply Nat.add_le_add_right _ 10
  apply Nat.add_le_add
  · exact Checker.score_within _ (len _ _).1 (len _ _).2
  exact mark_steps _ _ _ (len _ _).1 (len _ _).2

theorem screen_log (k : Nat) {Y : Fin t → Joint.Pair m} (len : ∀ i, Sized q (Y i)) :
    TraceCode.Sized q (screen q k Y).value := by
  rw [screen_value]
  intro j
  simp only [batch,retain]
  split
  · exact len _ _
  exact ⟨Nat.zero_le _,fun _ _ h ↦ by cases h⟩

def score (q k : Nat) (Y : Fin t → Joint.Pair m) : Tick Nat :=
  let y := screen q k Y
  let a := Panel.First.Meter.score q k y.value
  ⟨a.value,y.steps+a.steps+2⟩

theorem score_value (q k : Nat) (Y : Fin t → Joint.Pair m) :
    (score q k Y).value = Panel.width q k (batch q k Y) := by
  simp only [score,screen_value,Panel.First.Meter.score_value,Panel.First.sizeAt]
  exact ite_eq_left (List.all_eq_true.mpr (fun i _ ↦ clear q k _))

def cost (m q t : Nat) := filterCost m q t + Panel.Meter.price m q (t*2) 0 + 2

theorem cost_poly {m q t : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q) (pt : PolyBound t) :
    PolyBound (fun z ↦ cost (m z) (q z) (t z)) :=
  ((filter_poly pm pq pt).add (Panel.Meter.price_poly pm pq
    (pt.mul (PolyBound.const 2)) (PolyBound.const 0))).add (PolyBound.const 2)

theorem score_steps (k : Nat) {Y : Fin t → Joint.Pair m} (len : ∀ i, Sized q (Y i)) :
    (score q k Y).steps ≤ cost m q t :=
  Nat.add_le_add_right (Nat.add_le_add (screen_steps k len)
    (Panel.First.Meter.score_steps _ _ _ (screen_log k len))) 2

end Meter

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Paired
