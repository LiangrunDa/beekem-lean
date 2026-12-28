module

public import Proofs.BeeKEM.Security.PhaseLearningColorRelayCover
public import Proofs.BeeKEM.Security.PhaseCostBatchIndex

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Relay.Meter

open Wide Wide.Select Wide.Select.Common
open Pack (Feature Labeling)
open Pack.Labeling (Cells sameLog)
open HeldOut (Trace)
open Cost (Tick)
open Cost.Path (table_value table_steps)
open Lottery (Short)
open Select.Meter.Log (fillBound fill_poly testSome_value)
open Learning.Meter (TraceCode)
open Teach.Closure.Meter (Store Represents rounds rounds_steps rounds_poly roundPrice
  start start_steps startPrice)

variable {m q W n : Nat} {F : Feature m q W} {Y : Fin n → Trace m}
    (R : Store m q 1 W n) (b : Fin n)

def single (a : Fin n) :=
  { R a with target := fun j ↦ decide (a = b) && (R a).target j }

def prepare : Tick (Store m q 1 W n) :=
  Cost.Path.table fun a ↦
    let bits := Cost.Path.table fun j ↦ ⟨decide (a = b) && (R a).target j,6⟩
    ⟨{ R a with target := bits.value },bits.steps+5⟩

theorem prepare_value : (prepare R b).value = single R b := by
  simp only [prepare,table_value]
  rfl

def prepareCost (q n : Nat) := fillBound n (fillBound (q+1) 6 + 5)

theorem prepare_steps : (prepare R b).steps ≤ prepareCost q n := by
  apply table_steps
  intro a
  apply Nat.add_le_add_right _ 5
  apply table_steps
  exact fun _ ↦ le_rfl

theorem prepare_poly {q n : Nat → Nat} (pq : PolyBound q) (pn : PolyBound n) :
    PolyBound (fun z ↦ prepareCost (q z) (n z)) :=
  fill_poly pn ((fill_poly (pq.add (PolyBound.const 1)) (PolyBound.const 6)).add (PolyBound.const 5))

variable (h : Represents R (records F Y))
include h

theorem next_eq (prev : Cells n q) (a : Fin n) (s : Wide.Slot q) :
    (Teach.Closure.Meter.next (single R b) prev a s).value =
      (records F Y).prior (records F Y).group b prev s ((records F Y).view a s) := by
  rw [Bool.eq_iff_iff,Labeling.prior_iff]
  simp only [Teach.Closure.Meter.next,single,testSome_value,h.group,h.view,h.prior,h.target,
    List.any_eq_true,List.mem_finRange,true_and,Bool.and_eq_true,Bool.or_eq_true,
    decide_eq_true_eq,Labeling.sameLog_iff,Common.target_iff,Scan.rosterRow_iff]
  constructor
  · rintro ⟨x,⟨_,eq⟩,⟨rfl,hit⟩|old⟩
    · exact .inl ⟨eq,hit⟩
    exact .inr ⟨x,rfl,eq,old⟩
  rintro (⟨eq,hit⟩|⟨x,_,eq,old⟩)
  · exact ⟨b,⟨rfl,eq⟩,.inl ⟨rfl,hit⟩⟩
  exact ⟨x,⟨rfl,eq⟩,.inr old⟩

theorem rounds_eq (d : Nat) :
    (rounds (single R b) d).value =
      (records F Y).spreadTable (records F Y).group b d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [rounds,Teach.Closure.Meter.grid_value,ih,next_eq R b h,Labeling.spreadTable]

theorem frozen (a : Fin n) (s : Wide.Slot q) :
    (rounds (single R b) (q+1)).value[a.val][s.val] = (projected F Y a b).row s := by
  rw [Bool.eq_iff_iff,rounds_eq R b h,
    Labeling.spreadTable_iff _ _ _ _ _ _ (Nat.le_add_right _ _)]
  exact (projected_iff (F := F) (v := Y) a b (.inr s)).symm

theorem start_eq (a : Fin n) (x : User m) :
    (start R (rounds (single R b) (q+1)).value 0 x).value =
      (projected F Y a b).initial x := by
  rw [Bool.eq_iff_iff]
  refine Iff.trans ?_ (projected_iff (F := F) (v := Y) a b (.inl x)).symm
  have full := fun j s ↦ (records F Y).spreadTable_iff (records F Y).group b
    (q+1) j s (Nat.le_add_right _ _)
  rw [rounds_eq R b h]
  change _ ↔ (records F Y).Spread (records F Y).group b (.inl x)
  simp only [Teach.Closure.Meter.start,testSome_value,h.group,h.initial,List.any_eq_true,List.mem_finRange,
    true_and,Bool.and_eq_true,decide_eq_true_eq,Scan.rosterLeaf_iff,full,Labeling.spread_leaf_iff]
  rfl

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Relay.Meter
