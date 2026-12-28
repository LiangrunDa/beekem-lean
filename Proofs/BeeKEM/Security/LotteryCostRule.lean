module

public import Proofs.BeeKEM.Security.LotteryCostScan

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Audit

open Cost (Tick scan_poly)
open Meter.Log (Tables records testAll testAll_value testAll_steps testBound test_poly
  needsLeaf_steps leafBound)

variable {m q N : Nat} (M : Mask m q) (g : DAG) (r : Tables m) (qs : List (Query (User m)))

def roster : Tick Bool :=
  testAll (q+1) fun e ↦
    let names := testAll (m+1) fun b ↦
      let a := leaf g r qs e b
      ⟨decide (a.value = true → M.initial b = true), a.steps + 3⟩
    let rows := testAll (q+1) fun z ↦
      let a := edge g r qs e z
      ⟨decide (a.value = true → M.row z = true), a.steps + 3⟩
    ⟨decide (M.row e = true → names.value = true ∧ rows.value = true), names.steps + rows.steps + 5⟩

theorem roster_value : (roster M g (records qs) qs).value = Scan.rostered M g qs := by
  simp only [roster, testAll_value, leaf_value, edge_value, Scan.rostered]

def rosterBound (m q N : Nat) :=
  testBound (q+1) (testBound (m+1) (leafBound m N + reportBound N q + 4 + 3) +
    testBound (q+1) (edgeBound m q N + 3) + 5)

theorem roster_steps (len : qs.length ≤ N) (ok : Meter.Log.Fits r N) :
    (roster M g r qs).steps ≤ rosterBound m q N := by
  apply testAll_steps
  intro e
  apply Nat.add_le_add_right _ 5
  apply Nat.add_le_add
  · apply testAll_steps
    intro b
    apply Nat.add_le_add_right _ 3
    exact Nat.add_le_add_right (Nat.add_le_add (needsLeaf_steps g r qs e b len ok)
      (report_steps g qs b e len)) 4
  · exact testAll_steps fun z ↦ Nat.add_le_add_right (edge_steps g r qs e z len ok) 3

theorem roster_poly {m q N : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q) (pn : PolyBound N) :
    PolyBound (fun z ↦ rosterBound (m z) (q z) (N z)) :=
  let one := PolyBound.const 1
  let two := PolyBound.const 2
  let three := PolyBound.const 3
  let four := PolyBound.const 4
  let five := PolyBound.const 5
  let users := pm.add one
  let slots := pq.add one
  let updates := scan_poly pn three
  let older := scan_poly pn (PolyBound.const 6)
  let report := report_poly pn pq
  let pair := ((updates.add (older.add three)).add report).add (PolyBound.const 16)
  let row := test_poly users ((updates.add (test_poly users pair)).add two)
  let entered := ((scan_poly pn four).add (scan_poly pn five)).add one
  let refresh := scan_poly pn (older.add (PolyBound.const 7))
  let orig := ((entered.add refresh).add (test_poly users (updates.add (PolyBound.const 8)))).add three
  let names := test_poly users (((orig.add report).add four).add three)
  test_poly slots ((names.add (test_poly slots (row.add three))).add five)

def walletRule (k : Nat) : Tick Bool := (roster M g r qs).both (wallet M r k)

theorem walletRule_value (k : Nat) (i : Slot q) :
    (walletRule M g (records qs) qs k).value = Scan.walletRule k i M g qs := by
  simp only [walletRule, Tick.both, roster_value, wallet_value, Scan.walletRule]

def ruleBound (m q N : Nat) := rosterBound m q N + walletBound q N + 1

theorem walletRule_steps (k : Nat) (len : qs.length ≤ N) (ok : Meter.Log.Fits r N) :
    (walletRule M g r qs k).steps ≤ ruleBound m q N :=
  Nat.add_le_add_right (Nat.add_le_add (roster_steps M g r qs len ok) (wallet_steps M r k ok)) 1

theorem rule_poly {m q N : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q) (pn : PolyBound N) :
    PolyBound (fun z ↦ ruleBound (m z) (q z) (N z)) :=
  ((roster_poly pm pq pn).add (wallet_poly pq pn)).add (PolyBound.const 1)

end Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Audit
