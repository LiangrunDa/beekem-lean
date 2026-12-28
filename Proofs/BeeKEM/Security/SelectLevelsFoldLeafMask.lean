module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSignAll

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

namespace Storage

open Agreement
open Phase.Private.Single
open Reserve (Covers Protects skip tip)
open EndFilter (Test)

variable {Ω : Type} {k Q : Nat} {i : Slot q} {p : Instant.Rule (User m)} {F : Test (User m)}
    {t : Transcript (User m)} {x : User m}

variable {j : Slot q} {N R : Nat} {b : User m}

namespace Branch

variable {d : Nat} {g : Request m q} {a : Axis m q} {v : Bool}
    {live : Event m → Prop} {p : Event m} {M : ArrayAt m q}

namespace Cells

variable {r s : Event m} {f : Axis m q → Prop}

open Cost (Tick ViewBound scanBound scan_poly)
open Wide.Select.Meter.Log (Tables records extract extract_value extract_steps extractBound
  extract_poly fits testAll testAll_steps testBound testAll_value test_poly)

def inspect (C : Mask m q) (k : Nat) (t : Transcript (User m)) : Tick Bool :=
  let tab := extract t.log
  let slots := testAll (q+1) fun i ↦
    let users := testAll (m+1) fun x ↦
      let e := Reserve.read t.dag (i.val+1) x t.log
      let check := testAll (q+1) fun j ↦
        let owe := debt tab.value k i x j
        ⟨C (i,x,j) true (decide (e = j.val+1)) && C (i,x,j) false owe.value,owe.steps+10⟩
      ⟨check.value,scanBound t.log.length 24 + check.steps + 4⟩
    ⟨users.value,users.steps + 2⟩
  ⟨slots.value,tab.steps + slots.steps + 2⟩

theorem inspect_iff (C : Mask m q) (k : Nat) (t : Transcript (User m)) :
    (inspect C k t).value = true ↔ Allow C k t := by
  have eq (y : Slot q) (x : User m) (j : Slot q) :
      (debt (records t.log) k y x j).value = due k y t x j :=
    Bool.eq_iff_iff.mpr (debt_iff t k y x j)
  simp only [inspect,extract_value,testAll_value,List.all_eq_true,List.mem_finRange,
    true_implies,Bool.and_eq_true,Reserve.read_eq,eq,Allow,Prod.forall,Bool.forall_bool,
    bit,last,ite_true,Bool.false_eq_true,ite_false,and_comm]
  rfl

def inspectFee (m q N : Nat) := extractBound N + testBound (q+1)
  (testBound (m+1) (scanBound N 24 + testBound (q+1) (debtFee N+10) + 4) + 2) + 2

theorem inspect_steps (C : Mask m q) (k : Nat) (len : t.log.length ≤ N) (views : ViewBound t.log N) :
    (inspect C k t).steps ≤ inspectFee m q N := by
  have fit : Wide.Select.Meter.Log.Fits (extract t.log).value N := by
    rw [extract_value]
    exact fits len views
  refine Nat.add_le_add_right (Nat.add_le_add (extract_steps len) (testAll_steps ?_)) _
  intro i
  refine Nat.add_le_add_right (testAll_steps ?_) _
  intro x
  refine Nat.add_le_add_right (Nat.add_le_add (Cost.scan_mono len le_rfl) (testAll_steps ?_)) _
  exact fun j ↦ Nat.add_le_add_right (debt_steps fit k i x j) 10

theorem inspect_poly {m q N : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q) (pn : PolyBound N) :
    PolyBound (fun z ↦ inspectFee (m z) (q z) (N z)) :=
  let row := test_poly (pq.add (PolyBound.const 1)) ((debt_poly pn).add (PolyBound.const 10))
  let col := ((scan_poly pn (PolyBound.const 24)).add row).add (PolyBound.const 4)
  let users := (test_poly (pm.add (PolyBound.const 1)) col).add (PolyBound.const 2)
  ((extract_poly pn).add (test_poly (pq.add (PolyBound.const 1)) users)).add (PolyBound.const 2)

end Cells

end Branch

end Storage

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
