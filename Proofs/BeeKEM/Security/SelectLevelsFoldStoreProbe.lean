module

public import Proofs.BeeKEM.Security.SelectLevelsFoldStoreRows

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

open Cost (Tick ViewBound someOf someOf_steps scanBound scan_poly)
open Wide.Select.Meter.Log (Tables records extract extract_value extract_steps extractBound
  extract_poly fits testAll testAll_steps testBound testAll_value test_poly
  rotated rotated_value rotated_steps)
open Lottery.Audit (issued issued_steps issued_value issueBound)
open Wide.Select.Meter (first_steps first_value)

def debt (r : Tables m) (k : Nat) (i : Slot q) (x : User m) (j : Slot q) : Tick Bool :=
  someOf r.leaks fun v ↦
    let rot := rotated r x (j.val+1)
    let num := issued r v.2 x (j.val+1)
    ⟨decide (j ≤ i ∧ x = v.1 ∧ j.val+1 ∈ v.2 ∧ rot.value = true ∧ num.value < k),
      rot.steps + num.steps + 13⟩

theorem debt_iff (t : Transcript (User m)) (k : Nat) (i : Slot q) (x : User m) (j : Slot q) :
    (debt (records t.log) k i x j).value = true ↔ due k i t x j = true := by
  have eq : (records t.log).leaks = Scan.leaks t.log := rfl
  have eq' : (records t.log).updates = Scan.updates t.log := rfl
  simp only [debt,Cost.someOf_true,Prod.exists,eq,Scan.mem_leaks,
    decide_eq_true_eq,rotated_value,issued_value,eq',Scan.mem_updates,due_iff]
  constructor
  · rintro ⟨b,s,leak,le,rfl,yes⟩
    exact ⟨le,s,leak,yes⟩
  rintro ⟨le,s,leak,yes⟩
  exact ⟨x,s,leak,le,rfl,yes⟩

def debtFee (N : Nat) := scanBound N (scanBound N 3 + issueBound N + 13)

theorem debt_steps {r : Tables m} (fit : Wide.Select.Meter.Log.Fits r N)
    (k : Nat) (i : Slot q) (x : User m) (j : Slot q) :
    (debt r k i x j).steps ≤ debtFee N :=
  someOf_steps fit.leaks fun _ mem ↦ Nat.add_le_add_right (Nat.add_le_add
    (rotated_steps r _ _ fit) (issued_steps r _ _ _ fit (fit.view _ mem))) _

theorem debt_poly {N : Nat → Nat} (pn : PolyBound N) :
    PolyBound (fun z ↦ debtFee (N z)) :=
  let lookup := scan_poly pn (PolyBound.const 3)
  let each := ((lookup.add lookup).add (PolyBound.const 4)).add (PolyBound.const 2)
  let one := PolyBound.const 1
  let issue := (((scan_poly pn each).add one).add pn).add one
  scan_poly pn ((lookup.add issue).add (PolyBound.const 13))

def probe (B : Table m q) (k : Nat) (i : Slot q) (t : Transcript (User m)) : Tick Bool :=
  let tab := extract t.log
  let users := testAll (m+1) fun x ↦
    let e := Reserve.read t.dag (i.val+1) x t.log
    let check := testAll (q+1) fun j ↦
      let owe := debt tab.value k i x j
      ⟨decide ((e = j.val+1 → B x j = true) ∧ (owe.value = true → B x j = false)),owe.steps+10⟩
    ⟨check.value,scanBound t.log.length 24 + check.steps + 4⟩
  ⟨users.value,tab.steps + users.steps + 2⟩

theorem probe_iff (B : Table m q) (k : Nat) (i : Slot q) (t : Transcript (User m)) :
    (probe B k i t).value = true ↔ Matches B k i t := by
  simp only [probe,extract_value,testAll_value,List.all_eq_true,List.mem_finRange,
    true_implies,decide_eq_true_eq,Reserve.read_eq,debt_iff,Matches,last,forall_and]

end Storage

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
