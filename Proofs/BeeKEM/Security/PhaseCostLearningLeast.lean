module

public import Proofs.BeeKEM.Security.PhaseLearningLeast
public import Proofs.BeeKEM.Security.PhaseCostLearningFamily
public import Proofs.BeeKEM.Security.LotteryCostRoster

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.Meter

open IdealSecret Wide Wide.Select Wide.Select.Common
open Wide.Select.Common.Pack.Keyed (Policy)
open Wide.Select.Common.Pack.Keyed.Meter (Routine Builder)
open Wide.Select.Common.Pack.Meter (Slicer)
open Cost (Tick ViewBound)
open Lottery (Short)

open Cost (scanBound scan_poly someOf someOf_steps)
open Cost.Path (table_value table_steps)
open Select.Meter.Log (some_value testSome testSome_value testSome_steps testBound test_poly
  fillBound fill_poly)
open Compile (unrestricted AccessCode)

variable {m q N : Nat} (t : Transcript (User m))

def entry (i : Wide.Slot q) : Tick (Bool × Mask m q) :=
  let ask := someOf t.log ((unrestricted m).address i)
  let up := someOf t.log fun x ↦ ⟨Screen.updateAt (i.val+1) x,3⟩
  let deps := Lottery.Audit.least t.dag t.log i
  ⟨(ask.value && up.value,deps.value),ask.steps+up.steps+deps.steps+5⟩

theorem entry_value (i : Wide.Slot q) :
    (entry t i).value = (Common.target (Common.all m) t.log i,rosterLeast t.dag t.log i) := by
  simp only [entry,Lottery.Audit.least_value,some_value,AccessCode.address_value,Common.target]

def entryBound (m q N : Nat) :=
  scanBound N (1+5) + scanBound N 3 + Lottery.Audit.leastBound m q N + 5

theorem entry_steps (i : Wide.Slot q) (len : t.log.length ≤ N) (views : ViewBound t.log N) :
    (entry t i).steps ≤ entryBound m q N := by
  apply Nat.add_le_add_right _ 5
  apply Nat.add_le_add _ (Lottery.Audit.least_steps _ _ _ len views)
  exact Nat.add_le_add (someOf_steps len fun x _ ↦
    (unrestricted m).address_steps i AccessCode.unrestricted_within x)
    (someOf_steps len fun _ _ ↦ le_rfl)

def close (q : Nat) (t : Transcript (User m)) : Tick (Mask m q) :=
  let cache := Cost.Path.table fun i : Wide.Slot q ↦ entry t i
  let initial := Cost.Path.table fun u : User m ↦ testSome (q+1) fun i ↦
    let e := cache.value i
    ⟨e.1 && e.2.initial u,4⟩
  let rows := Cost.Path.table fun s : Wide.Slot q ↦ testSome (q+1) fun i ↦
    let e := cache.value i
    ⟨e.1 && e.2.row s,4⟩
  ⟨⟨initial.value,rows.value⟩,cache.steps+initial.steps+rows.steps+4⟩

theorem close_value (q : Nat) (t : Transcript (User m)) :
    (close q t).value = Learning.least q t := by
  simp only [close,table_value,testSome_value,entry_value,Learning.least]

def closeBound (m q N : Nat) := fillBound (q+1) (entryBound m q N) +
  fillBound (m+1) (testBound (q+1) 4) + fillBound (q+1) (testBound (q+1) 4) + 4

theorem close_steps (q : Nat) (t : Transcript (User m))
    (len : t.log.length ≤ N) (views : ViewBound t.log N) :
    (close q t).steps ≤ closeBound m q N := by
  apply Nat.add_le_add_right _ 4
  apply Nat.add_le_add
  · apply Nat.add_le_add
    · exact table_steps fun i ↦ entry_steps t i len views
    · exact table_steps fun _ ↦ testSome_steps fun _ ↦ le_rfl
  · exact table_steps fun _ ↦ testSome_steps fun _ ↦ le_rfl

theorem close_poly {m q N : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q) (pn : PolyBound N) :
    PolyBound (fun z ↦ closeBound (m z) (q z) (N z)) :=
  let one := PolyBound.const 1
  let four := PolyBound.const 4
  let slots := pq.add one
  let field := test_poly slots four
  let per := (((scan_poly pn (PolyBound.const (1+5))).add (scan_poly pn (PolyBound.const 3))).add
    (Lottery.Audit.least_poly pm pq pn)).add (PolyBound.const 5)
  (((fill_poly slots per).add (fill_poly (pm.add one) field)).add (fill_poly slots field)).add four

def constant (P : Suite) (h : Nat) (D : Mask m q) : Code (Rule.constant P h D) where
  initial u _ := ⟨D.initial u,1⟩
  read s _ _ _ := ⟨D.row s,1⟩
  initial_value _ _ := rfl
  read_value _ _ _ _ := rfl

theorem constant_within (P : Suite) (h : Nat) (D : Mask m q) {p : Nat} (pos : 1 ≤ p) :
    (constant P h D).Within p :=
  ⟨fun _ _ ↦ pos,fun _ _ _ _ _ _ ↦ pos⟩

end Proofs.BeeKEM.Security.Live.Phase.Learning.Meter
