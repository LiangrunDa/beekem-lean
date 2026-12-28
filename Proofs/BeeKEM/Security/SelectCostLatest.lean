module

public import Proofs.BeeKEM.Security.GeneralSelectLatestScan
public import Proofs.BeeKEM.Security.SelectCostMenu

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Meter

open Cost (Tick scanBound scan_poly ViewBound)

namespace Log

open Cost (every every_steps)

section Past

variable {m q N : Nat} (M : Mask m q) (g : DAG) (r : Tables m)
    (qs : List (Query (User m))) (i : Nat) (x : User m)

def latest (e : Nat) : Tick Bool :=
  let up := every r.updates fun z ↦
    ⟨decide (z.1 = x → z.2 ∈ g.atEvent i → z.2 ≤ e), 6⟩
  ⟨decide (e ∈ g.atEvent i) && up.value, up.steps + 3⟩

theorem latest_value (e : Nat) :
    (latest g (records qs) i x e).value = Scan.latest g qs i x e := by
  simp only [latest, every_value, records, Scan.latest]

theorem latest_steps (e : Nat) (ok : Fits r N) :
    (latest g r i x e).steps ≤ scanBound N 6 + 3 := by
  apply Nat.add_le_add_right _ 3
  exact every_steps ok.updates fun _ _ ↦ le_rfl

def latestRow : Tick Bool :=
  every r.updates fun z ↦
    let b := latest g r i x z.2
    ⟨decide (z.1 = x → z.2 ∈ g.past i → b.value = true → M.row (Repeated.slot q z.2) = true),
      b.steps + 9⟩

theorem latestRow_value :
    (latestRow M g (records qs) i x).value = Scan.latestRow M g qs i x := by
  simp only [latestRow, every_value, latest_value, Scan.latestRow]
  rfl

def latestRowBound (N : Nat) := scanBound N (scanBound N 6 + 3 + 9)

theorem latestRow_steps (ok : Fits r N) :
    (latestRow M g r i x).steps ≤ latestRowBound N :=
  every_steps ok.updates fun z _ ↦ Nat.add_le_add_right (latest_steps g r i x z.2 ok) 9

def latestPast : Tick Bool :=
  every r.updates fun z ↦
    let names := testAll (m+1) fun a ↦
      let b := refreshed r a (g.past z.2)
      let y := latestRow M g r z.2 a
      ⟨decide (a ≠ z.1 → (M.initial a = true ∨ b.value = true) ∧ y.value = true),
        b.steps + y.steps + 7⟩
    ⟨decide (0 < z.2 → z.2 ≤ q+1 → M.row (Repeated.slot q z.2) = true → names.value = true),
      names.steps + 9⟩

theorem latestPast_value :
    (latestPast M g (records qs)).value = Scan.latestPast M g qs := by
  simp only [latestPast, testAll_value, every_value, refreshed_value, latestRow_value, Scan.latestPast]
  rfl

def latestPastBound (m N : Nat) :=
  scanBound N (testBound (m+1) (refreshBound N + latestRowBound N + 7) + 9)

theorem latestPast_steps (ok : Fits r N) :
    (latestPast M g r).steps ≤ latestPastBound m N := by
  apply every_steps ok.updates
  intro z _
  apply Nat.add_le_add_right _ 9
  apply testAll_steps
  intro b
  exact Nat.add_le_add_right (Nat.add_le_add (refreshed_steps r b (g.past z.2) ok)
    (latestRow_steps M g r z.2 b ok)) 7

theorem latestPast_poly {m N : Nat → Nat} (pm : PolyBound m) (pn : PolyBound N) :
    PolyBound (fun z ↦ latestPastBound (m z) (N z)) :=
  let seven := PolyBound.const 7
  let nine := PolyBound.const 9
  let updates := scan_poly pn (PolyBound.const 6)
  let refresh := scan_poly pn (updates.add seven)
  let row := scan_poly pn ((updates.add (PolyBound.const 3)).add nine)
  let name := (refresh.add row).add seven
  scan_poly pn ((test_poly (pm.add (PolyBound.const 1)) name).add nine)

end Past

variable {m q L N : Nat} (C : Menu m q L) (k : Nat) (i : Slot q)
    (g : DAG) (r : Tables m) (qs : List (Query (User m)))

def testLatest (a : Fin L) : Tick Bool :=
  let M := C.mask i a
  let z := (latestPast M g r).both (timed M g r k (i.val+1))
  ⟨z.value, z.steps + 4⟩

theorem testLatest_value (a : Fin L) :
    (testLatest C k i g (records qs) a).value = Scan.latestRule k i (C.mask i a) g qs := by
  simp only [testLatest, Tick.both, timed_value, latestPast_value, Scan.latestRule]

def latestRuleBound (m q N : Nat) := latestPastBound m N + timedBound m q N + 1 + 4

theorem testLatest_steps (ok : Fits r N) (a : Fin L) :
    (testLatest C k i g r a).steps ≤ latestRuleBound m q N :=
  Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add
    (latestPast_steps _ g r ok) (timed_steps _ g r k _ ok)) 1) 4

def pickLatest : Tick (Fin L) :=
  let log := extract qs
  let a := first (testLatest C k i g log.value) (List.finRange L)
  ⟨a.value.getD C.fallback, log.steps + 3*L + a.steps + 4⟩

theorem pickLatest_value :
    (pickLatest C k i g qs).value = C.pick (Scan.latestRule k) i g qs := by
  simp only [pickLatest, extract_value, first_value, testLatest_value, Menu.pick]

def pickLatestBound (m q L N : Nat) :=
  extractBound N + 3*L + scanBound L (latestRuleBound m q N) + 4

theorem pickLatest_steps (len : qs.length ≤ N) (views : ViewBound qs N) :
    (pickLatest C k i g qs).steps ≤ pickLatestBound m q L N := by
  apply Nat.add_le_add_right _ 4
  apply Nat.add_le_add (Nat.add_le_add_right (extract_steps len) _)
  apply first_steps List.length_finRange.le
  have ok : Fits (extract qs).value N := by rw [extract_value]; exact fits len views
  exact fun a _ ↦ testLatest_steps C k i g _ ok a

theorem pickLatest_poly {m q L N : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (pl : PolyBound L) (pn : PolyBound N) :
    PolyBound (fun z ↦ pickLatestBound (m z) (q z) (L z) (N z)) :=
  let time := (((latestPast_poly pm pn).add (timed_poly pm pq pn)).add
    (PolyBound.const 1)).add (PolyBound.const 4)
  (((extract_poly pn).add ((PolyBound.const 3).mul pl)).add (scan_poly pl time)).add
    (PolyBound.const 4)

end Log

section Single

variable {m q L : Nat} (C : Menu m q L) (k : Nat)

def latestClassifier : Classifier (C.byLatest k).part where
  run i tr := Log.pickLatest C k i tr.dag tr.log
  correct i tr := Log.pickLatest_value C k i tr.dag tr.log

theorem latestClassifier_within : (latestClassifier C k).Within (Log.pickLatestBound m q L (q+1)) :=
  fun i tr len views ↦ Log.pickLatest_steps C k i tr.dag tr.log len views

end Single

variable {P : Nat → Suite} {bits m q h L unit : Nat → Nat} (C : Menus m q L)

def latestPlans : Strategies m q L := fun z k ↦ (C z k).byLatest k

def latestClassifiers : Classifiers (latestPlans C) := fun z k ↦ latestClassifier (C z k) k

abbrev latestBound (m q L : Nat → Nat) :=
  fun z ↦ Log.pickLatestBound (m z) (q z) (L z) (q z+1)

theorem latest_poly (pm : PolyBound m) (pq : PolyBound q) (pl : PolyBound L) :
    PolyBound (latestBound m q L) :=
  Log.pickLatest_poly pm pq pl (pq.add (PolyBound.const 1))

theorem latest_bounded : Bounded (latestClassifiers C) (latestBound m q L) :=
  fun z k _ ↦ latestClassifier_within (C z k) k

open IdealSecret

variable {hh : ∀ z, 0 < h z} {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (bits z)}

theorem raw_latest_cost {A : Actors P bits m} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h) (pl : PolyBound L)
    (pu : PolyBound unit) (queries : ∀ z, Game.QueryBound (A z) (q z + 1)) :
    let V := rawDevices (latestPlans C) (latestClassifiers C) hh e fill A pad
    RawGroups.TimedH V unit ∧ RawGroups.TimedE V unit ∧ RawGroups.TimedO V unit :=
  rawCost pm pq ph (latest_poly pm pq pl) pu (latest_bounded C) queries

theorem flex_latest_cost {A : Derived.Actors P bits m q} {enc : ∀ z, (P z).DK → Bits (bits z)}
    (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h) (pl : PolyBound L)
    (pu : PolyBound unit) (queries : ∀ z t, Game.QueryBound (A z t) (q z + 1)) :
    let V := installed (latestPlans C) (latestClassifiers C) hh enc fill A pad
    Flex.Machine.TimedH V unit ∧ Flex.Machine.TimedE V unit :=
  flexCost pm pq ph (latest_poly pm pq pl) pu (latest_bounded C) queries

end Proofs.BeeKEM.Security.Live.Wide.Select.Meter
