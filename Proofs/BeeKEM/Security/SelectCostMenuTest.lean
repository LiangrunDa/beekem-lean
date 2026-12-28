module

public import Proofs.BeeKEM.Security.SelectCostMenuInitial

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Meter.Log

open Cost (Tick every every_steps someOf someOf_steps scanBound scan_poly)

variable {m N q p : Nat}

def testAll (n : Nat) (f : Fin n → Tick Bool) : Tick Bool :=
  let a := every (List.finRange n) f
  ⟨a.value, a.steps + 3*n + 1⟩

theorem testAll_value (n : Nat) (f : Fin n → Tick Bool) :
    (testAll n f).value = (List.finRange n).all fun i ↦ (f i).value :=
  every_value _ _

def testBound (n p : Nat) := scanBound n p + 3*n + 1

theorem testAll_steps {n : Nat} {f : Fin n → Tick Bool} (each : ∀ i, (f i).steps ≤ p) :
    (testAll n f).steps ≤ testBound n p :=
  Nat.add_le_add_right (Nat.add_le_add_right
    (every_steps List.length_finRange.le (fun i _ ↦ each i)) _) _

theorem test_poly {n p : Nat → Nat} (pn : PolyBound n) (pp : PolyBound p) :
    PolyBound (fun z ↦ testBound (n z) (p z)) :=
  ((scan_poly pn pp).add ((PolyBound.const 3).mul pn)).add (PolyBound.const 1)

variable (M : Mask m q) (g : DAG) (r : Tables m) (qs : List (Query (User m))) (k c i : Nat)
    (x : User m) (s : View)

def timing : Tick Bool :=
  let advance := someOf r.updates fun z ↦ ⟨decide (z.2 ∈ s ∧ z.2 ∉ g.past c), 5⟩
  let latest := every r.updates fun z ↦ ⟨decide (z.1 = x → z.2 ∈ g.atEvent c → z.2 ≤ i), 6⟩
  let num := later r s x i
  let ok := decide (c ∈ s ∧ c ∉ g.past i) ||
    ((decide (i ∈ g.atEvent c) && (decide (k = 0) || advance.value)) ||
      ((decide (i ∈ g.atEvent c) && latest.value) || decide (k ≤ num.value)))
  ⟨ok, advance.steps + latest.steps + num.steps + 18⟩

theorem timing_value :
    (timing g (records qs) k c i x s).value = Scan.timing g qs k c i x s := by
  simp only [timing, later_value, every_value, some_value, Scan.timing, Scan.advanced, Scan.latest]
  rfl

def timingBound (N : Nat) := scanBound N 5 + scanBound N 6 + laterBound N + 18

theorem timing_steps (ok : Fits r N) (cap : s.card ≤ N) :
    (timing g r k c i x s).steps ≤ timingBound N := by
  apply Nat.add_le_add_right _ 18
  apply Nat.add_le_add _ (later_steps r s x i ok cap)
  apply Nat.add_le_add
  · exact someOf_steps ok.updates fun _ _ ↦ le_rfl
  · exact every_steps ok.updates fun _ _ ↦ le_rfl

def safeRow (e : Slot q) : Tick Bool :=
  let hits := every r.leaks fun z ↦
    let b := rotated r z.1 (e.val+1)
    let a := timing g r k c (e.val+1) z.1 z.2
    ⟨decide (e.val+1 ∈ z.2 → b.value = true → a.value = true), b.steps + a.steps + 6⟩
  ⟨decide (M.row e = true → hits.value = true), hits.steps + 3⟩

theorem safeRow_value (e : Slot q) :
    (safeRow M g (records qs) k c e).value = decide (M.row e = true →
      (Scan.leaks qs).all (fun z ↦ decide (e.val+1 ∈ z.2 → (z.1,e.val+1) ∈ Scan.updates qs →
        Scan.timing g qs k c (e.val+1) z.1 z.2 = true)) = true) := by
  simp only [safeRow, every_value, rotated_value, timing_value, decide_eq_true_eq]
  rfl

def rowBound (N : Nat) := scanBound N (scanBound N 3 + timingBound N + 6) + 3

theorem safeRow_steps (ok : Fits r N) (e : Slot q) :
    (safeRow M g r k c e).steps ≤ rowBound N := by
  apply Nat.add_le_add_right _ 3
  apply every_steps ok.leaks
  intro z hz
  exact Nat.add_le_add_right (Nat.add_le_add (rotated_steps r z.1 _ ok)
    (timing_steps g r k c _ z.1 z.2 ok (ok.view z hz))) 6

def timed : Tick Bool :=
  let names := testAll (m+1) fun a ↦
    let b := initial r k c a
    ⟨decide (M.initial a = true → b.value = true), b.steps + 3⟩
  names.both (testAll (q+1) (safeRow M g r k c))

theorem timed_value : (timed M g (records qs) k c).value = Scan.timed M g qs k c := by
  simp only [timed, testAll_value, Tick.both, initial_value, safeRow_value, Scan.timed]

def timedBound (m q N : Nat) :=
  testBound (m+1) (initialBound N + 3) + testBound (q+1) (rowBound N) + 1

theorem timed_steps (ok : Fits r N) : (timed M g r k c).steps ≤ timedBound m q N := by
  apply Nat.add_le_add_right _ 1
  apply Nat.add_le_add _ (testAll_steps (safeRow_steps M g r k c ok))
  exact testAll_steps fun a ↦ Nat.add_le_add_right (initial_steps r k c a ok) 3

theorem timed_poly {m q N : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q) (pn : PolyBound N) :
    PolyBound (fun z ↦ timedBound (m z) (q z) (N z)) :=
  let one := PolyBound.const 1
  let three := PolyBound.const 3
  let six := PolyBound.const 6
  let time := (((scan_poly pn (PolyBound.const 5)).add (scan_poly pn six)).add
    (later_poly pn)).add (PolyBound.const 18)
  let row := (scan_poly pn (((scan_poly pn three).add time).add six)).add three
  ((test_poly (pm.add one) ((initial_poly pn).add three)).add
    (test_poly (pq.add one) row)).add one

def refreshed : Tick Bool :=
  someOf r.updates fun u ↦
    let older := every r.joins fun z ↦
      ⟨decide (z.2.1 = x → z.2.2 ∈ s → z.2.2 < u.2), 6⟩
    ⟨decide (u.1 = x ∧ u.2 ∈ s ∧ 0 < u.2) && older.value, older.steps + 7⟩

theorem refreshed_value : (refreshed (records qs) x s).value = Scan.refreshed qs s x := by
  simp only [refreshed, every_value, some_value, Scan.refreshed, records]

def refreshBound (N : Nat) := scanBound N (scanBound N 6 + 7)

theorem refreshed_steps (ok : Fits r N) :
    (refreshed r x s).steps ≤ refreshBound N := by
  apply someOf_steps ok.updates
  intro a _
  apply Nat.add_le_add_right _ 7
  exact every_steps ok.joins fun _ _ ↦ le_rfl

def prepared : Tick Bool :=
  let names := testAll (m+1) fun a ↦
    let b := refreshed r a (g.past i)
    ⟨decide (a ≠ x → M.initial a = true ∨ b.value = true), b.steps + 6⟩
  names.both (every r.updates fun z ↦
    ⟨decide (z.2 ∈ g.past i → M.row (Repeated.slot q z.2) = true), 6⟩)

theorem prepared_value :
    (prepared M g (records qs) i x).value = Scan.prepared M g qs i x := by
  simp only [prepared, testAll_value, every_value, Tick.both, refreshed_value, Scan.prepared]
  rfl

def preparedBound (m N : Nat) := testBound (m+1) (refreshBound N + 6) + scanBound N 6 + 1

theorem prepared_steps (ok : Fits r N) :
    (prepared M g r i x).steps ≤ preparedBound m N := by
  apply Nat.add_le_add_right _ 1
  apply Nat.add_le_add
  · exact testAll_steps fun b ↦ Nat.add_le_add_right (refreshed_steps r b (g.past i) ok) 6
  · exact every_steps ok.updates fun _ _ ↦ le_rfl

def past : Tick Bool :=
  every r.updates fun z ↦
    let b := prepared M g r z.2 z.1
    ⟨decide (0 < z.2 → z.2 ≤ q+1 → M.row (Repeated.slot q z.2) = true → b.value = true),
      b.steps + 9⟩

theorem past_value : (past M g (records qs)).value = Scan.past M g qs := by
  simp only [past, every_value, prepared_value, Scan.past]
  rfl

def pastBound (m N : Nat) := scanBound N (preparedBound m N + 9)

theorem past_steps (ok : Fits r N) : (past M g r).steps ≤ pastBound m N :=
  every_steps ok.updates fun z _ ↦ Nat.add_le_add_right (prepared_steps M g r z.2 z.1 ok) 9

theorem past_poly {m N : Nat → Nat} (pm : PolyBound m) (pn : PolyBound N) :
    PolyBound (fun z ↦ pastBound (m z) (N z)) :=
  let one := PolyBound.const 1
  let six := PolyBound.const 6
  let earlier := scan_poly pn six
  let refresh := scan_poly pn (earlier.add (PolyBound.const 7))
  let ready := ((test_poly (pm.add one) (refresh.add six)).add earlier).add one
  scan_poly pn (ready.add (PolyBound.const 9))

end Proofs.BeeKEM.Security.Live.Wide.Select.Meter.Log
