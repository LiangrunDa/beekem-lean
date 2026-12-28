module

public import Proofs.BeeKEM.Security.GeneralSelectRequiredMenu
public import Proofs.BeeKEM.Security.SelectCostLatest

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Meter

open Cost (Tick scanBound scan_poly ViewBound)

namespace Log

open Cost (someOf someOf_true someOf_steps)

section Needs

variable {m q N p : Nat}

def testSome (n : Nat) (f : Fin n → Tick Bool) : Tick Bool :=
  let a := someOf (List.finRange n) f
  ⟨a.value, a.steps + 3*n + 1⟩

theorem testSome_value (n : Nat) (f : Fin n → Tick Bool) :
    (testSome n f).value = (List.finRange n).any fun i ↦ (f i).value :=
  some_value _ _

theorem testSome_steps {n : Nat} {f : Fin n → Tick Bool} (each : ∀ i, (f i).steps ≤ p) :
    (testSome n f).steps ≤ testBound n p :=
  Nat.add_le_add_right (Nat.add_le_add_right
    (someOf_steps List.length_finRange.le (fun i _ ↦ each i)) _) _

variable (M : Mask m q) (g : DAG) (r : Tables m) (qs : List (Query (User m)))
    (s : View) (i j : Slot q) (x : User m)

def created : Tick Bool :=
  someOf qs fun z ↦ ⟨match z with
    | .create a 0 => decide (a = x)
    | _ => false, 4⟩

theorem created_iff : (created qs x).value = true ↔ Query.create x 0 ∈ qs := by
  rw [created, someOf_true]
  constructor
  · rintro ⟨z,h,eq⟩
    cases z with
    | create a e =>
      cases e with
      | zero =>
        have eq' : a = x := of_decide_eq_true eq
        exact eq' ▸ h
      | succ => contradiction
    | _ => contradiction
  · exact fun h ↦ ⟨_, h, decide_eq_true rfl⟩

def entered : Tick Bool :=
  let joined := someOf r.joins fun z ↦ ⟨decide (z.2.1 = x ∧ z.2.2 ∈ s), 5⟩
  (created qs x).either joined

theorem entered_value : (entered (records qs) qs s x).value = Scan.entered qs s x := by
  rw [Bool.eq_iff_iff, Scan.entered_iff]
  simp only [entered, Tick.either_true, created_iff, someOf_true, records, Prod.exists,
    Scan.mem_joins, decide_eq_true_eq, Entered]
  exact or_congr_right ⟨fun ⟨a,_,e,add,rfl,mem⟩ ↦ ⟨e,mem,a,add⟩,
    fun ⟨e,mem,a,add⟩ ↦ ⟨a,x,e,add,rfl,mem⟩⟩

def enteredBound (N : Nat) := scanBound N 4 + scanBound N 5 + 1

theorem entered_steps (len : qs.length ≤ N) (ok : Fits r N) :
    (entered r qs s x).steps ≤ enteredBound N := by
  apply Nat.add_le_add_right _ 1
  apply Nat.add_le_add
  · exact someOf_steps len fun _ _ ↦ le_rfl
  · exact someOf_steps ok.joins fun _ _ ↦ le_rfl

def needsLeaf : Tick Bool :=
  let v := g.past (i.val+1)
  let a := entered r qs v x
  let b := refreshed r x v
  let hit := testSome (m+1) fun y ↦
    let rot := rotated r y (i.val+1)
    ⟨decide (rot.value = true ∧ x ≠ y ∧ a.value = true ∧ ¬ b.value = true), rot.steps + 8⟩
  ⟨hit.value, a.steps + b.steps + hit.steps + 3⟩

theorem needsLeaf_value :
    (needsLeaf g (records qs) qs i x).value = Scan.needsLeaf g qs i x := by
  simp only [needsLeaf, testSome_value, rotated_value, entered_value, refreshed_value,
    decide_eq_true_eq, Scan.needsLeaf]
  rfl

def leafBound (m N : Nat) :=
  enteredBound N + refreshBound N + testBound (m+1) (scanBound N 3 + 8) + 3

theorem needsLeaf_steps (len : qs.length ≤ N) (ok : Fits r N) :
    (needsLeaf g r qs i x).steps ≤ leafBound m N := by
  apply Nat.add_le_add_right _ 3
  apply Nat.add_le_add (Nat.add_le_add (entered_steps r qs _ x len ok) (refreshed_steps r x _ ok))
  exact testSome_steps fun y ↦ Nat.add_le_add_right (rotated_steps r y _ ok) 8

def needsRow : Tick Bool :=
  testSome (m+1) fun a ↦
    let up := rotated r a (i.val+1)
    let found := testSome (m+1) fun b ↦
      let rot := rotated r b (j.val+1)
      let last := latest g r (i.val+1) b (j.val+1)
      ⟨decide (up.value = true ∧ b ≠ a ∧ j.val+1 ∈ g.past (i.val+1) ∧
          rot.value = true ∧ last.value = true), rot.steps + last.steps + 12⟩
    ⟨found.value, up.steps + found.steps + 2⟩

theorem needsRow_value :
    (needsRow g (records qs) i j).value = Scan.needsRow g qs i j := by
  simp only [needsRow, testSome_value, rotated_value, latest_value, decide_eq_true_eq, Scan.needsRow]
  rfl

def dependencyBound (m N : Nat) :=
  testBound (m+1) (scanBound N 3 +
    testBound (m+1) (scanBound N 3 + (scanBound N 6 + 3) + 12) + 2)

theorem needsRow_steps (ok : Fits r N) :
    (needsRow g r i j).steps ≤ dependencyBound m N := by
  apply testSome_steps
  intro a
  apply Nat.add_le_add_right _ 2
  apply Nat.add_le_add (rotated_steps r a _ ok)
  exact testSome_steps fun b ↦ Nat.add_le_add_right
    (Nat.add_le_add (rotated_steps r b _ ok) (latest_steps g r _ b _ ok)) 12

def required : Tick Bool :=
  testAll (q+1) fun e ↦
    let names := testAll (m+1) fun b ↦
      let a := needsLeaf g r qs e b
      ⟨decide (a.value = true → M.initial b = true), a.steps + 3⟩
    let rows := testAll (q+1) fun z ↦
      let a := needsRow g r e z
      ⟨decide (a.value = true → M.row z = true), a.steps + 3⟩
    ⟨decide (M.row e = true → names.value = true ∧ rows.value = true), names.steps + rows.steps + 5⟩

theorem required_value :
    (required M g (records qs) qs).value = Scan.required M g qs := by
  simp only [required, testAll_value, needsLeaf_value, needsRow_value, Scan.required]

def requiredBound (m q N : Nat) :=
  testBound (q+1) (testBound (m+1) (leafBound m N + 3) +
    testBound (q+1) (dependencyBound m N + 3) + 5)

theorem required_steps (len : qs.length ≤ N) (ok : Fits r N) :
    (required M g r qs).steps ≤ requiredBound m q N := by
  apply testAll_steps
  intro e
  apply Nat.add_le_add_right _ 5
  exact Nat.add_le_add
    (testAll_steps fun b ↦ Nat.add_le_add_right (needsLeaf_steps g r qs e b len ok) 3)
    (testAll_steps fun z ↦ Nat.add_le_add_right (needsRow_steps g r e z ok) 3)

theorem required_poly {m q N : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q) (pn : PolyBound N) :
    PolyBound (fun z ↦ requiredBound (m z) (q z) (N z)) :=
  let one := PolyBound.const 1
  let three := PolyBound.const 3
  let five := PolyBound.const 5
  let updates := scan_poly pn three
  let older := scan_poly pn (PolyBound.const 6)
  let refresh := scan_poly pn (older.add (PolyBound.const 7))
  let entered := ((scan_poly pn (PolyBound.const 4)).add (scan_poly pn five)).add one
  let leaf := (((entered.add refresh).add
    (test_poly (pm.add one) (updates.add (PolyBound.const 8)))).add three)
  let pair := (updates.add (older.add three)).add (PolyBound.const 12)
  let row := test_poly (pm.add one) ((updates.add (test_poly (pm.add one) pair)).add
    (PolyBound.const 2))
  test_poly (pq.add one) (((test_poly (pm.add one) (leaf.add three)).add
    (test_poly (pq.add one) (row.add three))).add five)

end Needs
variable {m q L N : Nat} (C : Menu m q L) (k : Nat) (i : Slot q)
    (g : DAG) (r : Tables m) (qs : List (Query (User m)))

def testRequired (a : Fin L) : Tick Bool :=
  let M := C.mask i a
  let z := (required M g r qs).both (timed M g r k (i.val+1))
  ⟨z.value, z.steps + 4⟩

theorem testRequired_value (a : Fin L) :
    (testRequired C k i g (records qs) qs a).value = Scan.requiredRule k i (C.mask i a) g qs := by
  simp only [testRequired, Tick.both, timed_value, required_value, Scan.requiredRule]

def requiredRuleBound (m q N : Nat) := requiredBound m q N + timedBound m q N + 1 + 4

theorem testRequired_steps (len : qs.length ≤ N) (ok : Fits r N) (a : Fin L) :
    (testRequired C k i g r qs a).steps ≤ requiredRuleBound m q N :=
  Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add
    (required_steps _ g r qs len ok) (timed_steps _ g r k _ ok)) 1) 4

def pickRequired : Tick (Fin L) :=
  let log := extract qs
  let a := first (testRequired C k i g log.value qs) (List.finRange L)
  ⟨a.value.getD C.fallback, log.steps + 3*L + a.steps + 4⟩

theorem pickRequired_value :
    (pickRequired C k i g qs).value = C.pick (Scan.requiredRule k) i g qs := by
  simp only [pickRequired, extract_value, first_value, testRequired_value, Menu.pick]

def pickRequiredBound (m q L N : Nat) :=
  extractBound N + 3*L + scanBound L (requiredRuleBound m q N) + 4

theorem pickRequired_steps (len : qs.length ≤ N) (views : ViewBound qs N) :
    (pickRequired C k i g qs).steps ≤ pickRequiredBound m q L N := by
  apply Nat.add_le_add_right _ 4
  apply Nat.add_le_add (Nat.add_le_add_right (extract_steps len) _)
  apply first_steps List.length_finRange.le
  have ok : Fits (extract qs).value N := by rw [extract_value]; exact fits len views
  exact fun a _ ↦ testRequired_steps C k i g _ qs len ok a

theorem pickRequired_poly {m q L N : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (pl : PolyBound L) (pn : PolyBound N) :
    PolyBound (fun z ↦ pickRequiredBound (m z) (q z) (L z) (N z)) :=
  let time := (((required_poly pm pq pn).add (timed_poly pm pq pn)).add
    (PolyBound.const 1)).add (PolyBound.const 4)
  (((extract_poly pn).add ((PolyBound.const 3).mul pl)).add (scan_poly pl time)).add
    (PolyBound.const 4)

end Log

section Single

variable {m q L : Nat} (C : Menu m q L) (k : Nat)

def requiredClassifier : Classifier (C.byRequired k).part where
  run i tr := Log.pickRequired C k i tr.dag tr.log
  correct i tr := Log.pickRequired_value C k i tr.dag tr.log

theorem requiredClassifier_within : (requiredClassifier C k).Within (Log.pickRequiredBound m q L (q+1)) :=
  fun i tr len views ↦ Log.pickRequired_steps C k i tr.dag tr.log len views

end Single

variable {P : Nat → Suite} {bits m q h L unit : Nat → Nat} (C : Menus m q L)

def requiredPlans : Strategies m q L := fun z k ↦ (C z k).byRequired k

def requiredClassifiers : Classifiers (requiredPlans C) := fun z k ↦ requiredClassifier (C z k) k

abbrev requiredBound (m q L : Nat → Nat) :=
  fun z ↦ Log.pickRequiredBound (m z) (q z) (L z) (q z+1)

theorem required_poly (pm : PolyBound m) (pq : PolyBound q) (pl : PolyBound L) :
    PolyBound (requiredBound m q L) :=
  Log.pickRequired_poly pm pq pl (pq.add (PolyBound.const 1))

theorem required_bounded : Bounded (requiredClassifiers C) (requiredBound m q L) :=
  fun z k _ ↦ requiredClassifier_within (C z k) k

open IdealSecret

variable {hh : ∀ z, 0 < h z} {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (bits z)}

theorem raw_required_cost {A : Actors P bits m} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h) (pl : PolyBound L)
    (pu : PolyBound unit) (queries : ∀ z, Game.QueryBound (A z) (q z + 1)) :
    let V := rawDevices (requiredPlans C) (requiredClassifiers C) hh e fill A pad
    RawGroups.TimedH V unit ∧ RawGroups.TimedE V unit ∧ RawGroups.TimedO V unit :=
  rawCost pm pq ph (required_poly pm pq pl) pu (required_bounded C) queries

theorem flex_required_cost {A : Derived.Actors P bits m q} {enc : ∀ z, (P z).DK → Bits (bits z)}
    (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h) (pl : PolyBound L)
    (pu : PolyBound unit) (queries : ∀ z t, Game.QueryBound (A z t) (q z + 1)) :
    let V := installed (requiredPlans C) (requiredClassifiers C) hh enc fill A pad
    Flex.Machine.TimedH V unit ∧ Flex.Machine.TimedE V unit :=
  flexCost pm pq ph (required_poly pm pq pl) pu (required_bounded C) queries

end Proofs.BeeKEM.Security.Live.Wide.Select.Meter
