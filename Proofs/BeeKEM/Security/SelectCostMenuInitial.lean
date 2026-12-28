module

public import Proofs.BeeKEM.Security.SelectCostMenuLog

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Meter.Log

open Cost (Tick every every_steps someOf someOf_steps scanBound scan_poly)

variable {m N : Nat} (r : Tables m) (qs : List (Query (User m))) (k c : Nat)
    (s : View) (x : User m) (i : Nat)

def rotated : Tick Bool := someOf r.updates fun z ↦ ⟨decide (z = (x,i)), 3⟩

theorem rotated_value : (rotated r x i).value = decide ((x,i) ∈ r.updates) := by
  rw [Bool.eq_iff_iff]
  simp [rotated]

theorem rotated_steps (ok : Fits r N) :
    (rotated r x i).steps ≤ scanBound N 3 :=
  someOf_steps ok.updates fun _ _ ↦ le_rfl

def later : Tick Nat :=
  let hits := marked s fun j ↦ (Tick.both ⟨decide (i < j), 1⟩ (rotated r x j))
  ⟨hits.value.length, hits.steps + hits.value.length + 1⟩

theorem later_value : (later (records qs) s x i).value = Scan.later qs s x i := by
  simp only [later, marked_card, Scan.later]
  congr 1
  ext j
  simp only [marked_mem, Finset.mem_filter, Tick.both_true, rotated_value, records,
    decide_eq_true_eq]

def laterBound (N : Nat) :=
  scanBound N (1 + scanBound N 3 + 1 + 2) + 1 + N + 1

theorem later_steps (ok : Fits r N) (cap : s.card ≤ N) :
    (later r s x i).steps ≤ laterBound N :=
  Nat.add_le_add_right (Nat.add_le_add
    (marked_steps cap (fun j ↦ Nat.add_le_add_right
      (Nat.add_le_add (le_refl 1) (rotated_steps r x j ok)) 1))
    ((marked_length s _).trans cap)) 1

def lastAdd : Tick Nat :=
  let hits := marked s fun j ↦ someOf r.joins fun p ↦ ⟨decide (p.2 = (x,j)), 3⟩
  let a := maximum hits.value
  ⟨a.value, hits.steps + a.steps + 1⟩

theorem lastAdd_value : (lastAdd (records qs) s x).value = Scan.lastAdd qs s x := by
  simp only [lastAdd, maximum_value, Scan.lastAdd, Scan.added]
  congr 1
  ext j
  simp only [marked_mem, Finset.mem_filter, some_value, records]

def addBound (N : Nat) := scanBound N (scanBound N 3 + 2) + 1 + (N*3+1) + 1

theorem lastAdd_steps (ok : Fits r N) (cap : s.card ≤ N) :
    (lastAdd r s x).steps ≤ addBound N := by
  apply Nat.add_le_add_right _ 1
  apply Nat.add_le_add
  · apply marked_steps cap
    intro j
    exact someOf_steps ok.joins fun _ _ ↦ le_rfl
  · exact (maximum_steps _).trans (Nat.add_le_add_right
      (Nat.mul_le_mul_right 3 ((marked_length s _).trans cap)) 1)

def initAt : Tick Bool :=
  let a := lastAdd r s x
  let order := every r.updates fun z ↦
    ⟨decide (z.1 = x → z.2 ∈ s → c < z.2 → a.value < z.2), 8⟩
  let num := later r s x a.value
  ⟨(decide (c ∈ s) && order.value) || decide (k ≤ num.value),
    a.steps + order.steps + num.steps + 5⟩

theorem initAt_value : (initAt (records qs) k c s x).value = Scan.initAt qs s x k c := by
  simp only [initAt, every_value, lastAdd_value, later_value, Scan.initAt, Scan.afterAdds]
  rfl

def initBound (N : Nat) := addBound N + scanBound N 8 + laterBound N + 5

theorem initAt_steps (ok : Fits r N) (cap : s.card ≤ N) :
    (initAt r k c s x).steps ≤ initBound N := by
  apply Nat.add_le_add_right _ 5
  apply Nat.add_le_add _ (later_steps r s x _ ok cap)
  apply Nat.add_le_add (lastAdd_steps r s x ok cap)
  exact every_steps ok.updates fun _ _ ↦ le_rfl

def initial : Tick Bool := every r.leaks fun z ↦
  let b := initAt r k c z.2 x
  ⟨decide (z.1 = x → b.value = true), b.steps + 3⟩

theorem initial_value : (initial (records qs) k c x).value = Scan.initial qs k c x := by
  simp only [initial, every_value, initAt_value, Scan.initial]
  rfl

def initialBound (N : Nat) := scanBound N (initBound N + 3)

theorem initial_steps (ok : Fits r N) :
    (initial r k c x).steps ≤ initialBound N :=
  every_steps ok.leaks fun z hz ↦ Nat.add_le_add_right (initAt_steps r k c z.2 x ok (ok.view z hz)) 3

theorem later_poly {N : Nat → Nat} (pn : PolyBound N) :
    PolyBound (fun z ↦ laterBound (N z)) :=
  let each := (((PolyBound.const 1).add (scan_poly pn (PolyBound.const 3))).add
    (PolyBound.const 1)).add (PolyBound.const 2)
  (((scan_poly pn each).add (PolyBound.const 1)).add pn).add (PolyBound.const 1)

theorem initial_poly {N : Nat → Nat} (pn : PolyBound N) :
    PolyBound (fun z ↦ initialBound (N z)) :=
  let one := PolyBound.const 1
  let three := PolyBound.const 3
  let count := scan_poly pn ((scan_poly pn three).add (PolyBound.const 2))
  let a := ((count.add one).add ((pn.mul three).add one)).add one
  let v := (((a.add (scan_poly pn (PolyBound.const 8))).add (later_poly pn)).add
    (PolyBound.const 5)).add three
  scan_poly pn v

end Proofs.BeeKEM.Security.Live.Wide.Select.Meter.Log
