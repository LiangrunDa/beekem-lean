module

public import Proofs.BeeKEM.Security.SelectCostMenuTest

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Meter

open Cost (Tick scanBound scan_poly ViewBound)

namespace Log

variable {m q L N : Nat} (C : Menu m q L) (k : Nat) (i : Slot q)
    (g : DAG) (r : Tables m) (qs : List (Query (User m)))

def test (a : Fin L) : Tick Bool :=
  let M := C.mask i a
  let z := (past M g r).both (timed M g r k (i.val+1))
  ⟨z.value, z.steps + 4⟩

theorem test_value (a : Fin L) :
    (test C k i g (records qs) a).value = Scan.rule k i (C.mask i a) g qs := by
  simp only [test, Tick.both, timed_value, past_value, Scan.rule]

def ruleBound (m q N : Nat) := pastBound m N + timedBound m q N + 1 + 4

theorem test_steps (ok : Fits r N) (a : Fin L) :
    (test C k i g r a).steps ≤ ruleBound m q N :=
  Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add
    (past_steps _ g r ok) (timed_steps _ g r k _ ok)) 1) 4

def pick : Tick (Fin L) :=
  let log := extract qs
  let a := first (test C k i g log.value) (List.finRange L)
  ⟨a.value.getD C.fallback, log.steps + 3*L + a.steps + 4⟩

theorem pick_value :
    (pick C k i g qs).value = C.pick (Scan.rule k) i g qs := by
  simp only [pick, extract_value, first_value, test_value, Menu.pick]

def pickBound (m q L N : Nat) :=
  extractBound N + 3*L + scanBound L (ruleBound m q N) + 4

theorem pick_steps (len : qs.length ≤ N) (views : ViewBound qs N) :
    (pick C k i g qs).steps ≤ pickBound m q L N := by
  apply Nat.add_le_add_right _ 4
  apply Nat.add_le_add (Nat.add_le_add_right (extract_steps len) _)
  apply first_steps List.length_finRange.le
  have ok : Fits (extract qs).value N := by rw [extract_value]; exact fits len views
  exact fun a _ ↦ test_steps C k i g _ ok a

theorem pick_poly {m q L N : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (pl : PolyBound L) (pn : PolyBound N) :
    PolyBound (fun z ↦ pickBound (m z) (q z) (L z) (N z)) :=
  let time := (((past_poly pm pn).add (timed_poly pm pq pn)).add
    (PolyBound.const 1)).add (PolyBound.const 4)
  (((extract_poly pn).add ((PolyBound.const 3).mul pl)).add (scan_poly pl time)).add
    (PolyBound.const 4)

end Log

section Single

variable {m q L : Nat} (C : Menu m q L) (k : Nat)

def classifier : Classifier (C.byLog k).part where
  run i tr := Log.pick C k i tr.dag tr.log
  correct i tr := Log.pick_value C k i tr.dag tr.log

theorem classifier_within : (classifier C k).Within (Log.pickBound m q L (q+1)) :=
  fun i tr len views ↦ Log.pick_steps C k i tr.dag tr.log len views

end Single

abbrev Menus (m q L : Nat → Nat) := ∀ z, Nat → Menu (m z) (q z) (L z)

variable {P : Nat → Suite} {bits m q h L unit : Nat → Nat} (C : Menus m q L)

def menuPlans : Strategies m q L := fun z k ↦ (C z k).byLog k

def classifiers : Classifiers (menuPlans C) := fun z k ↦ classifier (C z k) k

abbrev menuBound (m q L : Nat → Nat) :=
  fun z ↦ Log.pickBound (m z) (q z) (L z) (q z+1)

theorem menu_poly (pm : PolyBound m) (pq : PolyBound q) (pl : PolyBound L) :
    PolyBound (menuBound m q L) :=
  Log.pick_poly pm pq pl (pq.add (PolyBound.const 1))

theorem menu_bounded : Bounded (classifiers C) (menuBound m q L) :=
  fun z k _ ↦ classifier_within (C z k) k

open IdealSecret

variable {hh : ∀ z, 0 < h z} {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (bits z)}

theorem raw_menu_cost {A : Actors P bits m} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h) (pl : PolyBound L)
    (pu : PolyBound unit) (queries : ∀ z, Game.QueryBound (A z) (q z + 1)) :
    let V := rawDevices (menuPlans C) (classifiers C) hh e fill A pad
    RawGroups.TimedH V unit ∧ RawGroups.TimedE V unit ∧ RawGroups.TimedO V unit :=
  rawCost pm pq ph (menu_poly pm pq pl) pu (menu_bounded C) queries

theorem flex_menu_cost {A : Derived.Actors P bits m q} {enc : ∀ z, (P z).DK → Bits (bits z)}
    (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h) (pl : PolyBound L)
    (pu : PolyBound unit) (queries : ∀ z t, Game.QueryBound (A z t) (q z + 1)) :
    let V := installed (menuPlans C) (classifiers C) hh enc fill A pad
    Flex.Machine.TimedH V unit ∧ Flex.Machine.TimedE V unit :=
  flexCost pm pq ph (menu_poly pm pq pl) pu (menu_bounded C) queries

end Proofs.BeeKEM.Security.Live.Wide.Select.Meter
