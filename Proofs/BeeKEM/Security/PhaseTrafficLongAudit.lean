module

public import Proofs.BeeKEM.Security.PhaseTrafficLongSparseMain
public import Proofs.BeeKEM.Security.PhaseCostPruneFiltered

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Traffic.LongWindow.Sparse

open Wide Wide.Select Wide.Select.Common
open Learning.BatchFit.Prune.Filtered (possible)
open Learning.BatchFit.Prune.Filtered.Meter (mark_value mark_steps checkCost)
open Learning.Joint.Meter.Color
open Cost (Tick ViewBound)
open Learning.Meter (close_poly)
open Select.Meter.Log (extract_poly)
open Lottery.Audit (wallet_poly)
open Frontier (users)

variable {m q : Nat} {qs : List (Query (User m))}

def population (q : Nat) (qs : List (Query (User m))) : Tick Nat :=
  let xs := ID.collect (step q qs)
  ⟨xs.value.length,xs.steps + 2*xs.value.length + 2⟩

theorem population_value (q : Nat) (qs : List (Query (User m))) :
    (population q qs).value = (users qs).card := by
  simp only [population,ID.collect_value,step_value,count]

def populationCost (m q : Nat) := price m q 0 + 2*((m+1)*(q+3)) + 2

theorem population_steps (len : qs.length ≤ q+1) (views : ViewBound qs (q+1)) :
    (population q qs).steps ≤ populationCost m q := by
  have calcCost := ID.run_steps 0 (step q qs) (fun i ↦ step_steps i len views)
  have partialCost : (ID.collect (step q qs)).steps ≤ price m q 0 := by
    apply le_trans _ calcCost
    simp only [ID.run]
    omega
  exact Nat.add_le_add_right (Nat.add_le_add partialCost
    (Nat.mul_le_mul_left _ (ID.collect_length _))) _

def audit (q r : Nat) (g : DAG) (qs : List (Query (User m))) : Tick Bool :=
  let result := Learning.BatchFit.Prune.Filtered.Meter.mark q (qs.length+1)
    ⟨g,qs,false,false⟩
  let num := population q qs
  ⟨result.value.1 && decide (num.value ≤ r),result.steps+num.steps+2*qs.length+9⟩

theorem audit_iff (q r : Nat) (t : Transcript (User m)) :
    (audit q r t.dag t.log).value = true ↔ Clear q t ∧ (users t.log).card ≤ r := by
  simp only [audit,mark_value,population_value,Bool.and_eq_true,decide_eq_true_eq]
  rfl

theorem audit_nil (q r : Nat) (g : DAG) :
    (audit q r g ([] : List (Query (User m)))).value = true := by
  apply (audit_iff q r ⟨g,[],false,false⟩).mpr
  exact ⟨by_none (fun _ _ h ↦ by contradiction),by simp [users,Scan.leaks]⟩

def auditCost (m q : Nat) := checkCost m q + populationCost m q + 2*(q+1)+9

theorem audit_steps (q r : Nat) (g : DAG) (qs : List (Query (User m)))
    (len : qs.length ≤ q+1) (views : ViewBound qs (q+1)) :
    (audit q r g qs).steps ≤ auditCost m q :=
  Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add (mark_steps q _ ⟨g,qs,false,false⟩ len views) (population_steps len views))
    (Nat.mul_le_mul_left _ len)) _

theorem audit_poly {m q : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q) :
    PolyBound (fun z ↦ auditCost (m z) (q z)) :=
  let l := pq.add (PolyBound.const 1)
  let two := PolyBound.const 2
  let check := (((close_poly pm pq l).add (extract_poly l)).add
    (wallet_poly pq l)).add (PolyBound.const 6)
  let ids := ((price_poly pm pq 0).add
    (two.mul ((pm.add (PolyBound.const 1)).mul (pq.add (PolyBound.const 3))))).add two
  ((check.add ids).add (two.mul l)).add (PolyBound.const 9)

end Proofs.BeeKEM.Security.Live.Phase.Traffic.LongWindow.Sparse
