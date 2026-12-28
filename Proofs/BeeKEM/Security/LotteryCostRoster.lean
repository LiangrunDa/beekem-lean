module

public import Proofs.BeeKEM.Security.LotteryCostReplay

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Audit

open Cost (Tick scanBound scan_poly ViewBound)
open Cost.Path (table_value table_steps)
open Meter.Log (Tables records extract extract_value extract_steps extractBound extract_poly
  testSome testSome_value testSome_steps testBound test_poly fillBound fill_poly
  rotated rotated_value rotated_steps latest latest_value latest_steps
  needsLeaf needsLeaf_value needsLeaf_steps leafBound reachable reachable_steps
  reachableBound extendRows extendBound Edges)

variable {m q N : Nat} (g : DAG) (r : Tables m) (qs : List (Query (User m))) (i j : Slot q)

def edge : Tick Bool :=
  testSome (m+1) fun a ↦
    let up := rotated r a (i.val+1)
    let found := testSome (m+1) fun b ↦
      let rot := rotated r b (j.val+1)
      let last := latest g r (i.val+1) b (j.val+1)
      let src := report g qs b i
      ⟨decide (up.value = true ∧ b ≠ a ∧ j.val+1 ∈ g.past (i.val+1) ∧
          rot.value = true ∧ last.value = true ∧ src.value = some (some (j.val+1))),
        rot.steps + last.steps + src.steps + 16⟩
    ⟨found.value, up.steps + found.steps + 2⟩

theorem edge_value :
    (edge g (records qs) qs i j).value = Scan.rosterRow g qs i j := by
  simp only [edge, testSome_value, rotated_value, latest_value, report_value, decide_eq_true_eq,
    Scan.rosterRow]
  rfl

def edgeBound (m q N : Nat) :=
  testBound (m+1) (scanBound N 3 +
    testBound (m+1) (scanBound N 3 + (scanBound N 6 + 3) + reportBound N q + 16) + 2)

theorem edge_steps (len : qs.length ≤ N) (ok : Meter.Log.Fits r N) :
    (edge g r qs i j).steps ≤ edgeBound m q N := by
  apply testSome_steps
  intro a
  apply Nat.add_le_add_right _ 2
  apply Nat.add_le_add (rotated_steps r a _ ok)
  exact testSome_steps fun b ↦ Nat.add_le_add_right
    (Nat.add_le_add (Nat.add_le_add (rotated_steps r b _ ok) (latest_steps g r _ b _ ok))
      (report_steps g qs b i len)) 16

def matrix (q : Nat) : Tick (Edges q) :=
  Cost.Path.table fun i ↦ Cost.Path.table (edge g r qs i)

theorem reached (d : Nat) :
    (reachable (matrix g (records qs) qs q).value i d).value j = true ↔
      j ∈ (rosterDescent g qs).reached i d := by
  induction d generalizing j with
  | zero =>
    simp only [reachable, table_value, decide_eq_true_eq, Descent.reached, Finset.mem_singleton]
  | succ d ih =>
    simp only [reachable, extendRows, matrix, table_value, testSome_value, Bool.or_eq_true,
      List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true, edge_value,
      Scan.rosterRow_iff, Descent.step_iff]
    simp only [matrix, table_value, edge_value] at ih
    simp_rw [ih]
    rfl

def leaf (b : User m) : Tick Bool :=
  let old := needsLeaf g r qs i b
  let src := report g qs b i
  ⟨old.value && decide (src.value = some none), old.steps + src.steps + 4⟩

theorem leaf_value (b : User m) :
    (leaf g (records qs) qs i b).value = Scan.rosterLeaf g qs i b := by
  simp only [leaf, needsLeaf_value, report_value, Scan.rosterLeaf]

def leaves (rows : Slot q → Bool) : Tick (User m → Bool) :=
  Cost.Path.table fun b ↦ testSome (q+1) fun j ↦
    let cut := leaf g r qs j b
    ⟨rows j && cut.value, cut.steps + 2⟩

def closure : Tick (Mask m q) :=
  let graph := matrix g r qs q
  let rows := reachable graph.value i i.val
  let xs := leaves g r qs rows.value
  ⟨⟨xs.value, rows.value⟩, graph.steps + rows.steps + xs.steps + 2⟩

theorem closure_value : (closure g (records qs) qs i).value = rosterLeast g qs i := by
  apply Mask.mk.injEq _ _ _ _ |>.mpr
  constructor
  · funext b
    rw [Bool.eq_iff_iff]
    simp only [leaves, table_value, testSome_value, List.any_eq_true, List.mem_finRange,
      true_and, Bool.and_eq_true, reached, leaf_value, decide_eq_true_eq]
  · funext j
    rw [Bool.eq_iff_iff]
    simp only [reached, decide_eq_true_eq]

def closureBound (m q N : Nat) :=
  fillBound (q+1) (fillBound (q+1) (edgeBound m q N)) + reachableBound q q +
    fillBound (m+1) (testBound (q+1) (leafBound m N + reportBound N q + 4 + 2)) + 2

theorem closure_steps (len : qs.length ≤ N) (ok : Meter.Log.Fits r N) :
    (closure g r qs i).steps ≤ closureBound m q N := by
  apply Nat.add_le_add_right _ 2
  apply Nat.add_le_add
  · apply Nat.add_le_add
    · exact table_steps fun a ↦ table_steps fun b ↦ edge_steps g r qs a b len ok
    · exact (reachable_steps _ i i.val).trans
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ i.isLt)) _)
  · apply table_steps
    intro b
    apply testSome_steps
    intro a
    apply Nat.add_le_add_right _ 2
    exact Nat.add_le_add_right (Nat.add_le_add (needsLeaf_steps g r qs a b len ok)
      (report_steps g qs b a len)) 4

def least : Tick (Mask m q) :=
  let log := extract qs
  let z := closure g log.value qs i
  ⟨z.value, log.steps + z.steps + 2⟩

theorem least_value : (least g qs i).value = rosterLeast g qs i := by
  simp only [least, extract_value, closure_value]

def leastBound (m q N : Nat) := extractBound N + closureBound m q N + 2

theorem least_steps (len : qs.length ≤ N) (views : ViewBound qs N) :
    (least g qs i).steps ≤ leastBound m q N := by
  apply Nat.add_le_add_right _ 2
  simp only [extract_value]
  exact Nat.add_le_add (extract_steps len) (closure_steps g _ qs i len (Meter.Log.fits len views))

theorem closure_poly {m q N : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q) (pn : PolyBound N) :
    PolyBound (fun z ↦ closureBound (m z) (q z) (N z)) :=
  let one := PolyBound.const 1
  let two := PolyBound.const 2
  let three := PolyBound.const 3
  let four := PolyBound.const 4
  let users := pm.add one
  let slots := pq.add one
  let updates := scan_poly pn three
  let older := scan_poly pn (PolyBound.const 6)
  let report := report_poly pn pq
  let pair := ((updates.add (older.add three)).add report).add (PolyBound.const 16)
  let row := test_poly users ((updates.add (test_poly users pair)).add two)
  let graph := fill_poly slots (fill_poly slots row)
  let step := fill_poly slots ((test_poly slots four).add three)
  let reach := (fill_poly slots one).add (pq.mul (step.add two))
  let entered := ((scan_poly pn four).add (scan_poly pn (PolyBound.const 5))).add one
  let refresh := scan_poly pn (older.add (PolyBound.const 7))
  let orig := ((entered.add refresh).add (test_poly users (updates.add (PolyBound.const 8)))).add three
  let leaf := (orig.add report).add four
  let names := fill_poly users (test_poly slots (leaf.add two))
  ((graph.add reach).add names).add two

theorem least_poly {m q N : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q) (pn : PolyBound N) :
    PolyBound (fun z ↦ leastBound (m z) (q z) (N z)) :=
  ((extract_poly pn).add (closure_poly pm pq pn)).add (PolyBound.const 2)

end Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Audit
