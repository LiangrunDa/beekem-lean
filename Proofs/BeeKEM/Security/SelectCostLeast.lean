module

public import Proofs.BeeKEM.Security.SelectCostRequired

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Meter.Log

open Cost (Tick scanBound scan_poly)
open Cost.Path (table_steps table_value)

variable {m q N : Nat}

def fillBound (n p : Nat) := n * (p+3) + 2

theorem fill_poly {n p : Nat → Nat} (pn : PolyBound n) (pp : PolyBound p) :
    PolyBound (fun z ↦ fillBound (n z) (p z)) :=
  (pn.mul (pp.add (PolyBound.const 3))).add (PolyBound.const 2)

abbrev Edges (q : Nat) := Slot q → Slot q → Bool

def edges (q : Nat) (g : DAG) (r : Tables m) : Tick (Edges q) :=
  Cost.Path.table fun i ↦ Cost.Path.table (needsRow g r i)

theorem edges_value (g : DAG) (qs : List (Query (User m))) (i j : Slot q) :
    (edges q g (records qs)).value i j = Scan.needsRow g qs i j := by
  simp only [edges, table_value, needsRow_value]

def edgesBound (m q N : Nat) := fillBound (q+1) (fillBound (q+1) (dependencyBound m N))

theorem edges_steps (q : Nat) (g : DAG) (r : Tables m) (ok : Fits r N) :
    (edges q g r).steps ≤ edgesBound m q N :=
  table_steps fun i ↦ table_steps fun j ↦ needsRow_steps g r i j ok

variable (a : Edges q) (i : Slot q)

def extendRows (old : Slot q → Bool) : Tick (Slot q → Bool) :=
  Cost.Path.table fun j ↦
    let past := testSome (q+1) fun u ↦ ⟨old u && a u j, 4⟩
    ⟨old j || past.value, past.steps + 3⟩

def extendBound (q : Nat) := fillBound (q+1) (testBound (q+1) 4 + 3)

theorem extendRows_steps (old : Slot q → Bool) :
    (extendRows a old).steps ≤ extendBound q := by
  apply table_steps
  intro j
  apply Nat.add_le_add_right _ 3
  exact testSome_steps fun _ ↦ le_rfl

def reachable : Nat → Tick (Slot q → Bool)
  | 0 => Cost.Path.table fun j ↦ ⟨decide (j = i), 1⟩
  | d+1 =>
    let old := reachable d
    let rows := extendRows a old.value
    ⟨rows.value, old.steps + rows.steps + 2⟩

theorem reachable_iff (g : DAG) (qs : List (Query (User m))) (d : Nat) (j : Slot q) :
    (reachable (edges q g (records qs)).value i d).value j = true ↔
      j ∈ Scan.reached g qs i d := by
  induction d generalizing j with
  | zero =>
    simp only [reachable, table_value, decide_eq_true_eq, Scan.reached, Finset.mem_singleton]
  | succ d ih =>
    simp only [reachable, extendRows, table_value, testSome_value, Bool.or_eq_true,
      List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true, edges_value,
      Scan.needsRow_iff, ih, Scan.step_iff]

def reachableBound (q d : Nat) := fillBound (q+1) 1 + d * (extendBound q + 2)

theorem reachable_steps (d : Nat) :
    (reachable a i d).steps ≤ reachableBound q d := by
  induction d with
  | zero =>
    rw [reachableBound, Nat.zero_mul, Nat.add_zero]
    exact table_steps (p := 1) fun _ ↦ le_rfl
  | succ d ih =>
    simp only [reachable]
    have step := extendRows_steps a (reachable a i d).value
    unfold reachableBound at *
    rw [Nat.succ_mul]
    omega

variable (g : DAG) (r : Tables m) (qs : List (Query (User m)))

def leaves (rows : Slot q → Bool) : Tick (User m → Bool) :=
  Cost.Path.table fun x ↦ testSome (q+1) fun j ↦
    let cut := needsLeaf g r qs j x
    ⟨rows j && cut.value, cut.steps + 2⟩

def leavesBound (m q N : Nat) := fillBound (m+1) (testBound (q+1) (leafBound m N + 2))

theorem leaves_steps (rows : Slot q → Bool) (len : qs.length ≤ N) (ok : Fits r N) :
    (leaves g r qs rows).steps ≤ leavesBound m q N := by
  apply table_steps
  intro x
  apply testSome_steps
  intro j
  exact Nat.add_le_add_right (needsLeaf_steps g r qs j x len ok) 2

def closeMask : Tick (Mask m q) :=
  let graph := edges q g r
  let rows := reachable graph.value i q
  let xs := leaves g r qs rows.value
  ⟨⟨xs.value, rows.value⟩, graph.steps + rows.steps + xs.steps + 2⟩

theorem closeMask_value :
    (closeMask i g (records qs) qs).value = least g qs i := by
  apply Mask.mk.injEq _ _ _ _ |>.mpr
  constructor
  · funext b
    rw [Bool.eq_iff_iff]
    simp only [leaves, table_value, testSome_value, List.any_eq_true, List.mem_finRange,
      true_and, Bool.and_eq_true, reachable_iff, needsLeaf_value, decide_eq_true_eq]
  · funext j
    rw [Bool.eq_iff_iff]
    simp only [reachable_iff, decide_eq_true_eq]

def closureBound (m q N : Nat) :=
  edgesBound m q N + reachableBound q q + leavesBound m q N + 2

theorem closeMask_steps (len : qs.length ≤ N) (ok : Fits r N) :
    (closeMask i g r qs).steps ≤ closureBound m q N := by
  apply Nat.add_le_add_right _ 2
  apply Nat.add_le_add _ (leaves_steps g r qs _ len ok)
  exact Nat.add_le_add (edges_steps q g r ok) (reachable_steps _ i q)

def leastMask (i : Slot q) : Tick (Mask m q) :=
  let log := extract qs
  let mask := closeMask i g log.value qs
  ⟨mask.value, log.steps + mask.steps + 2⟩

theorem leastMask_value : (leastMask g qs i).value = least g qs i := by
  simp only [leastMask, extract_value, closeMask_value]

def leastBound (m q N : Nat) := extractBound N + closureBound m q N + 2

theorem leastMask_steps (len : qs.length ≤ N) :
    (leastMask g qs i).steps ≤ leastBound m q N := by
  apply Nat.add_le_add_right _ 2
  simp only [extract_value]
  let clean : Tables m := ⟨Scan.updates qs, Scan.joins qs, []⟩
  have ok : Fits clean N := ⟨(List.length_filterMap_le _ _).trans len,
    (List.length_filterMap_le _ _).trans len, Nat.zero_le _, by simp [clean]⟩
  exact Nat.add_le_add (extract_steps len) (closeMask_steps i g clean qs len ok)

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
  let pair := (updates.add (older.add three)).add (PolyBound.const 12)
  let row := test_poly users ((updates.add (test_poly users pair)).add two)
  let graph := fill_poly slots (fill_poly slots row)
  let step := fill_poly slots ((test_poly slots four).add three)
  let reach := (fill_poly slots one).add (pq.mul (step.add two))
  let entered := ((scan_poly pn four).add (scan_poly pn (PolyBound.const 5))).add one
  let refresh := scan_poly pn (older.add (PolyBound.const 7))
  let leaf := ((entered.add refresh).add (test_poly users (updates.add (PolyBound.const 8)))).add three
  let names := fill_poly users (test_poly slots (leaf.add two))
  ((graph.add reach).add names).add two

theorem least_poly {m q N : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q) (pn : PolyBound N) :
    PolyBound (fun z ↦ leastBound (m z) (q z) (N z)) :=
  ((extract_poly pn).add (closure_poly pm pq pn)).add (PolyBound.const 2)

end Proofs.BeeKEM.Security.Live.Wide.Select.Meter.Log
