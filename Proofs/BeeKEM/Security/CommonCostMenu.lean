module

public import Proofs.BeeKEM.Security.CommonCostProgram
public import Proofs.BeeKEM.Security.CommonMenu
public import Proofs.BeeKEM.Security.LotteryCostRule

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Compile

open Cost (Tick ViewBound scanBound scan_poly someOf someOf_steps)
open Meter.Log (Tables records extract extract_value extract_steps extractBound extract_poly
  testAll testAll_value testAll_steps testBound test_poly some_value)
open Select.Meter (first_value first_steps)
open Lottery.Audit (walletRule walletRule_value walletRule_steps ruleBound rule_poly)

variable {m q L p b N : Nat}

structure AccessCode (use : Access m) where
  run : User m → Nat → Tick Bool
  correct : ∀ a c, (run a c).value = use a c

def unrestricted (m : Nat) : AccessCode (all m) where
  run _ _ := ⟨true,1⟩
  correct _ _ := rfl

namespace AccessCode

variable {use : Access m} (U : AccessCode use) (qs : List (Query (User m))) (i : Slot q)

def Within (p : Nat) := ∀ a c, (U.run a c).steps ≤ p

theorem unrestricted_within : (unrestricted m).Within 1 := fun _ _ ↦ le_rfl

def address : Query (User m) → Tick Bool
  | .challenge a c d =>
    let u := U.run a c
    ⟨u.value && decide (d = i.val+1),u.steps + 5⟩
  | _ => ⟨false,1⟩

theorem address_value (x : Query (User m)) : (U.address i x).value = addresses use i x := by
  cases x <;> simp [address, addresses, U.correct]

theorem address_steps (limit : U.Within p) (x : Query (User m)) :
    (U.address i x).steps ≤ p+5 := by
  cases x with
  | challenge a c => exact Nat.add_le_add_right (limit a c) 5
  | _ => change 1 ≤ p+5; omega

def check (M : Mask m q) : Tick Bool :=
  testAll (q+1) fun j ↦
    let ask := someOf qs (U.address j)
    let up := someOf qs fun x ↦ ⟨Screen.updateAt (j.val+1) x,3⟩
    ⟨!(ask.value && up.value) || M.row j,ask.steps + up.steps + 4⟩

theorem check_value (M : Mask m q) : (U.check qs M).value =
    ((List.finRange (q+1)).all fun j ↦ !(target use qs j) || M.row j) := by
  simp only [check, testAll_value, some_value, address_value, target]

def price (q N p : Nat) := testBound (q+1) (scanBound N (p+5) + scanBound N 3 + 4)

theorem check_steps (M : Mask m q) (limit : U.Within p) (len : qs.length ≤ N) :
    (U.check qs M).steps ≤ price q N p := by
  apply testAll_steps
  intro j
  apply Nat.add_le_add_right _ 4
  exact Nat.add_le_add (someOf_steps len fun x _ ↦ U.address_steps j limit x)
    (someOf_steps len fun _ _ ↦ le_rfl)

theorem price_poly {q N p : Nat → Nat} (pq : PolyBound q) (pn : PolyBound N) (pp : PolyBound p) :
    PolyBound (fun z ↦ price (q z) (N z) (p z)) :=
  test_poly (pq.add (PolyBound.const 1)) (((scan_poly pn (pp.add (PolyBound.const 5))).add
    (scan_poly pn (PolyBound.const 3))).add (PolyBound.const 4))

end AccessCode

structure Source (C : Menu m q L) where
  build : Fin L → Tick (Mask m q)
  correct : ∀ r, (build r).value = C.mask r

namespace Source

variable {C : Menu m q L} {use : Access m} (V : Source C) (U : AccessCode use)
    (k : Nat) (t : Transcript (User m)) (log : Tables m) (j : Fin L)

def Within (b : Nat) := ∀ r, (V.build r).steps ≤ b

def valid : Tick Bool :=
  let M := V.build j
  let hit := U.check t.log M.value
  let ok := walletRule M.value t.dag log t.log k
  ⟨hit.value && ok.value, M.steps + hit.steps + ok.steps + 2⟩

theorem valid_value :
    (V.valid U k t (records t.log) j).value = fits use k t (C.mask j) := by
  simp only [valid, V.correct, AccessCode.check_value, walletRule_value _ _ _ k (0 : Slot q)]
  rfl

def trialPrice (m q b p : Nat) :=
  b + AccessCode.price q (q+1) p + ruleBound m q (q+1) + 2

theorem valid_steps (build : V.Within b) (access : U.Within p) (len : t.log.length ≤ q+1)
    (ok : Meter.Log.Fits log (q+1)) :
    (V.valid U k t log j).steps ≤ trialPrice m q b p :=
  Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (build j)
    (U.check_steps _ _ access len)) (walletRule_steps _ _ _ _ _ len ok)) 2

def seek : Tick (Option (Fin L)) :=
  let r := extract t.log
  let hit := Select.Meter.first (V.valid U k t r.value) (List.finRange L)
  ⟨hit.value,r.steps + hit.steps + 4*L + 3⟩

theorem seek_value : (V.seek U k t).value =
    (List.finRange L).find? (fun i ↦ fits use k t (C.mask i)) := by
  simp only [seek, extract_value, first_value, valid_value]

def price (m q L b p : Nat) :=
  extractBound (q+1) + scanBound L (trialPrice m q b p) + 4*L + 3 + 4 + b

theorem seek_steps (build : V.Within b) (access : U.Within p) (len : t.log.length ≤ q+1)
    (views : ViewBound t.log (q+1)) :
    (V.seek U k t).steps + 4 ≤ price m q L b p := by
  apply le_trans _ (Nat.le_add_right _ b)
  apply Nat.add_le_add_right _ 4
  apply Nat.add_le_add_right _ 3
  apply Nat.add_le_add_right _ (4*L)
  apply Nat.add_le_add (extract_steps len)
  have ok : Meter.Log.Fits (extract t.log).value (q+1) := by
    rw [extract_value]
    exact Meter.Log.fits len views
  exact first_steps List.length_finRange.le fun i _ ↦ V.valid_steps U k t _ i build access len ok

theorem seek_eq :
    decide ((V.seek U k t).value = some j) =
      (C.chosen k use t && decide (C.pick k use t = j)) := by
  rw [seek_value,Menu.chosen,Menu.pick]
  cases eq : (List.finRange L).find? (fun i ↦ fits use k t (C.mask i)) with
  | none =>
    have no := List.find?_eq_none.mp eq C.fallback (List.mem_finRange _)
    simp [Bool.eq_false_iff.mpr no]
  | some i =>
    have yes := List.find?_some eq
    simp [yes]

def program : Program (C.design k use) where
  build := V.build
  test i tr :=
    let r := V.seek U k tr
    ⟨decide (r.value = some i),r.steps+4⟩
  build_value := V.correct
  test_value i tr := V.seek_eq U k tr i

theorem within (build : V.Within b) (access : U.Within p) :
    (V.program U k).Within (price m q L b p) :=
  ⟨fun i ↦ (build i).trans (Nat.le_add_left b _),
    fun _ tr len views ↦ V.seek_steps U k tr build access len views⟩

theorem price_poly {m q L b p : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (pl : PolyBound L) (pb : PolyBound b) (pp : PolyBound p) :
    PolyBound (fun z ↦ price (m z) (q z) (L z) (b z) (p z)) :=
  let n := pq.add (PolyBound.const 1)
  let trial := ((pb.add (AccessCode.price_poly pq n pp)).add (rule_poly pm pq n)).add
    (PolyBound.const 2)
  let search := ((extract_poly n).add (scan_poly pl trial)).add ((PolyBound.const 4).mul pl)
  ((search.add (PolyBound.const 3)).add (PolyBound.const 4)).add pb

section Materialize

open Cost.Path (table_value table_steps)
open Meter.Log (fillBound fill_poly)

variable (initial : Fin L → User m → Tick Bool) (row : Fin L → Slot q → Tick Bool)
    (first : ∀ j x, (initial j x).value = (C.mask j).initial x)
    (later : ∀ j i, (row j i).value = (C.mask j).row i)

def byBits (first : ∀ j x, (initial j x).value = (C.mask j).initial x)
    (later : ∀ j i, (row j i).value = (C.mask j).row i) : Source C where
  build i :=
    let users := Cost.Path.table (initial i)
    let rows := Cost.Path.table (row i)
    ⟨⟨users.value,rows.value⟩,users.steps + rows.steps + 3⟩
  correct i := by simp only [table_value, first, later]

def cache (m q b : Nat) := fillBound (m+1) b + fillBound (q+1) b + 3

theorem byBits_within (x : ∀ j a, (initial j a).steps ≤ b) (y : ∀ j i, (row j i).steps ≤ b) :
    (byBits initial row first later).Within (cache m q b) :=
  fun i ↦ Nat.add_le_add_right (Nat.add_le_add (table_steps (x i)) (table_steps (y i))) 3

theorem cache_poly {m q b : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (pb : PolyBound b) : PolyBound (fun z ↦ cache (m z) (q z) (b z)) :=
  let one := PolyBound.const 1
  ((fill_poly (pm.add one) pb).add (fill_poly (pq.add one) pb)).add (PolyBound.const 3)

end Materialize

end Source
end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Compile
