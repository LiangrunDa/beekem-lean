module

public import Proofs.BeeKEM.Security.LotteryCostRoster

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Audit

open Cost (Tick every every_steps someOf someOf_steps scanBound scan_poly ViewBound)
open Meter.Log (Tables records extract extract_value extract_steps extractBound extract_poly
  testAll testAll_value testAll_steps testBound test_poly every_value some_value
  rotated rotated_value rotated_steps later later_value later_steps laterBound later_poly
  lastAdd lastAdd_value lastAdd_steps addBound marked_mem marked_length marked_card
  marked_steps allMarked allMarked_iff allMarked_steps allMarkedBound allMarked_poly)

variable {m q N : Nat} (M : Mask m q) (g : DAG) (r : Tables m) (qs : List (Query (User m)))
    (k : Nat) (s : View) (x : User m) (i : Nat)

def issued : Tick Nat :=
  let ids := Meter.Log.marked s fun j ↦
    let up := rotated r x j
    let add := someOf r.joins fun a ↦ ⟨decide (a.2 = (x,j)), 3⟩
    ⟨(add.value || up.value) && decide (i < j), add.steps + up.steps + 4⟩
  ⟨ids.value.length, ids.steps + ids.value.length + 1⟩

theorem issued_value : (issued (records qs) s x i).value = Scan.issuedAfter qs s x i := by
  simp only [issued, marked_card, Scan.issuedAfter]
  congr 1
  ext j
  simp only [marked_mem, Finset.mem_filter, Scan.personalEvents, Scan.added, Finset.mem_union,
    some_value, rotated_value, records, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  tauto

def issueBound (N : Nat) := scanBound N (scanBound N 3 + scanBound N 3 + 4 + 2) + 1 + N + 1

theorem issued_steps (ok : Meter.Log.Fits r N) (cap : s.card ≤ N) :
    (issued r s x i).steps ≤ issueBound N := by
  apply Nat.add_le_add_right _ 1
  apply Nat.add_le_add _ ((marked_length s _).trans cap)
  apply marked_steps cap
  intro j
  apply Nat.add_le_add_right _ 4
  apply Nat.add_le_add _ (rotated_steps r x j ok)
  exact someOf_steps ok.joins fun _ _ ↦ le_rfl

def wallet : Tick Bool :=
  every r.leaks fun z ↦
    let join := lastAdd r z.2 z.1
    let num := later r z.2 z.1 join.value
    let all := testAll (q+1) fun j ↦
      let up := rotated r z.1 (j.val+1)
      let n := issued r z.2 z.1 (j.val+1)
      ⟨decide (M.row j = true → j.val+1 ∈ z.2 → up.value = true → k ≤ n.value),
        up.steps + n.steps + 9⟩
    ⟨decide (M.initial z.1 = true → k ≤ num.value) && all.value,
      join.steps + num.steps + all.steps + 6⟩

theorem wallet_value : (wallet M (records qs) k).value = Scan.outsideWallet M qs k := by
  simp only [wallet, every_value, lastAdd_value, later_value, testAll_value, rotated_value,
    issued_value, decide_eq_true_eq, Scan.outsideWallet]
  rfl

def walletBound (q N : Nat) :=
  scanBound N (addBound N + laterBound N +
    testBound (q+1) (scanBound N 3 + issueBound N + 9) + 6)

theorem wallet_steps (ok : Meter.Log.Fits r N) : (wallet M r k).steps ≤ walletBound q N := by
  apply every_steps ok.leaks
  intro a ha
  have cap := ok.view a ha
  apply Nat.add_le_add_right _ 6
  apply Nat.add_le_add (Nat.add_le_add (lastAdd_steps r _ _ ok cap) (later_steps r _ _ _ ok cap))
  exact testAll_steps fun j ↦ Nat.add_le_add_right
    (Nat.add_le_add (rotated_steps r _ _ ok) (issued_steps r _ _ _ ok cap)) 9

def available (a : Slot q) : Tick Bool :=
  let log := extract qs
  let mask := closure g log.value qs a
  let pass := wallet mask.value log.value k
  ⟨pass.value, log.steps + mask.steps + pass.steps + 3⟩

theorem available_value (a : Slot q) :
    (available g qs k a).value = Scan.walletClear g qs k a := by
  simp only [available, extract_value, closure_value, wallet_value, Scan.walletClear]

def availableBound (m q N : Nat) := extractBound N + closureBound m q N + walletBound q N + 3

theorem available_steps (a : Slot q) (len : qs.length ≤ N) (views : ViewBound qs N) :
    (available g qs k a).steps ≤ availableBound m q N := by
  have ok : Meter.Log.Fits (extract qs).value N := by
    rw [extract_value]
    exact Meter.Log.fits len views
  exact Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add (extract_steps len) (closure_steps g _ qs a len ok)) (wallet_steps _ _ k ok)) 3

variable (q : Nat) (tr : Transcript (User m))

def allClear (q k : Nat) (tr : Transcript (User m)) : Tick Bool :=
  allMarked k tr (fun a : Slot q ↦ available tr.dag tr.log k a)

theorem allClear_value : (allClear q k tr).value = clear q k tr := by
  rw [Bool.eq_iff_iff, allClear, allMarked_iff, clear_iff]
  simp only [available_value, Scan.walletClear, Scan.outsideWallet_iff]

def allClearBound (m q : Nat) := allMarkedBound q (availableBound m q (q+1))

theorem allClear_steps (len : tr.log.length ≤ q+1) (views : ViewBound tr.log (q+1)) :
    (allClear q k tr).steps ≤ allClearBound m q :=
  allMarked_steps k tr _ len views fun a ↦ available_steps tr.dag tr.log k a len views

theorem wallet_poly {q N : Nat → Nat} (pq : PolyBound q) (pn : PolyBound N) :
    PolyBound (fun z ↦ walletBound (q z) (N z)) :=
  let one := PolyBound.const 1
  let two := PolyBound.const 2
  let three := PolyBound.const 3
  let lookup := scan_poly pn three
  let add := (((scan_poly pn (lookup.add two)).add one).add ((pn.mul three).add one)).add one
  let each := ((lookup.add lookup).add (PolyBound.const 4)).add two
  let issue := (((scan_poly pn each).add one).add pn).add one
  let test := test_poly (pq.add one) ((lookup.add issue).add (PolyBound.const 9))
  scan_poly pn (((add.add (later_poly pn)).add test).add (PolyBound.const 6))

theorem available_poly {m q N : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (pn : PolyBound N) :
    PolyBound (fun z ↦ availableBound (m z) (q z) (N z)) :=
  (((extract_poly pn).add (closure_poly pm pq pn)).add (wallet_poly pq pn)).add (PolyBound.const 3)

theorem allClear_poly {m q : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q) :
    PolyBound (fun z ↦ allClearBound (m z) (q z)) :=
  allMarked_poly pq (available_poly pm pq (pq.add (PolyBound.const 1)))

end Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Audit
