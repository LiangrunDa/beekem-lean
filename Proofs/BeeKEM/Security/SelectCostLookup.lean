module

public import Proofs.BeeKEM.Security.SelectBook
public import Proofs.BeeKEM.Security.SelectMachine
public import Proofs.BeeKEM.Security.LinearPoolWideLayer

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Meter

open Cost (Tick scanBound scan_poly collect collect_steps collect_value)
open Cost.Path (gather gather_steps gather_value)

variable {α : Type} {P : Suite} {m q h N p : Nat}

def first (test : α → Tick Bool) : List α → Tick (Option α)
  | [] => ⟨none, 1⟩
  | x :: xs =>
    let a := test x
    if a.value then ⟨some x, a.steps + 1⟩ else
      let r := first test xs
      ⟨r.value, a.steps + r.steps + 1⟩

theorem first_value (test : α → Tick Bool) (xs : List α) :
    (first test xs).value = xs.find? fun x ↦ (test x).value := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [first, List.find?_cons]
    cases (test x).value <;> simp [ih]

theorem first_steps {test : α → Tick Bool} {xs : List α}
    (len : xs.length ≤ N) (each : ∀ x ∈ xs, (test x).steps ≤ p) :
    (first test xs).steps ≤ scanBound N p := by
  apply le_trans _ (Cost.scan_mono len (le_refl p))
  clear len
  induction xs with
  | nil => simp [first, scanBound]
  | cons x xs ih =>
    have a := each x List.mem_cons_self
    have b := ih fun y hy ↦ each _ (List.mem_cons_of_mem _ hy)
    simp only [first, List.length_cons, scanBound, Nat.succ_mul] at b ⊢
    split <;> dsimp only <;> omega

variable (M : Mask m q) (hh : 0 < h) (j : Slot q) (tab : Table P m q h) (x : Draw P m q h)
    (fill : P.SK) (bk : Book P)

def locate (p : P.PK) : Tick (Option (Index m q h)) :=
  let xs := gather fun i : Index m q h ↦ ⟨i, 1⟩
  let r := first (fun a ↦ ⟨usable j (M.allow j) tab p a, 12⟩) xs.value
  ⟨r.value, xs.steps + r.steps + 1⟩

theorem locate_value (p : P.PK) : (locate M j tab p).value = search j (M.allow j) tab p := by
  simp only [locate, gather_value, first_value]
  rfl

def locateBound (N : Nat) := N * 4 + 1 + scanBound N 12 + 1

theorem locate_steps (p : P.PK) : (locate M j tab p).steps ≤ locateBound (count m q h) := by
  apply Nat.add_le_add_right _ 1
  apply Nat.add_le_add (gather_steps (p := 1) (fun _ ↦ le_rfl))
  exact first_steps (by rw [gather_value, List.length_ofFn]) (fun _ _ ↦ le_rfl)

theorem locate_poly {N : Nat → Nat} (pn : PolyBound N) :
    PolyBound (fun z ↦ locateBound (N z)) :=
  (((pn.mul (PolyBound.const 4)).add (PolyBound.const 1)).add
    (scan_poly pn (PolyBound.const 12))).add (PolyBound.const 1)

def routedTo (p : P.PK) : Tick (Index m q h) :=
  let a := locate M j tab p
  ⟨a.value.getD (code m q h (spare j ⟨0, hh⟩)), a.steps + 4⟩

theorem routedTo_value (p : P.PK) : (routedTo M hh j tab p).value = route M hh j tab p := by
  cases eq : search j (M.allow j) tab p <;>
    simp [routedTo, locate_value, route, eligible, address, eq]

theorem routedTo_steps (p : P.PK) :
    (routedTo M hh j tab p).steps ≤ locateBound (count m q h) + 4 :=
  Nat.add_le_add_right (locate_steps M j tab p) 4

def load : Tick (Book P) :=
  let xs := gather fun i : Index m q h ↦ ⟨(code m q h).symm i, 3⟩
  let r := collect (fun a ↦ ⟨if M.mark a then none else some (x.1 a), 4⟩) xs.value
  ⟨r.value, xs.steps + r.steps + 1⟩

theorem load_value : (load M x).value = book M x := by
  simp only [load, gather_value, collect_value, book]

def loadBound (N : Nat) := N * 6 + 1 + scanBound N 4 + 1

theorem load_steps : (load M x).steps ≤ loadBound (count m q h) := by
  apply Nat.add_le_add_right _ 1
  apply Nat.add_le_add (gather_steps (p := 3) (fun _ ↦ le_rfl))
  exact collect_steps (by rw [gather_value, List.length_ofFn]) (fun _ _ ↦ le_rfl)

theorem load_poly {N : Nat → Nat} (pn : PolyBound N) :
    PolyBound (fun z ↦ loadBound (N z)) :=
  (((pn.mul (PolyBound.const 6)).add (PolyBound.const 1)).add
    (scan_poly pn (PolyBound.const 4))).add (PolyBound.const 1)

def access (p : P.PK) : Tick (Option (Batch.Pair P)) :=
  first (fun t ↦ ⟨decide (t.1 = p), 2⟩) bk

theorem access_steps (len : bk.length ≤ N) (p : P.PK) :
    (access bk p).steps ≤ scanBound N 2 :=
  first_steps len fun _ _ ↦ le_rfl

theorem access_known (p : P.PK) : (access bk p).value.isSome = known bk p := by
  rw [access, first_value, Bool.eq_iff_iff, Option.isSome_iff_ne_none, ne_eq,
    List.find?_eq_none, known, decide_eq_true_eq, List.mem_map]
  simp

theorem access_key (p : P.PK) :
    ((access bk p).value.map Prod.snd).getD fill = lookup fill bk p := by
  rw [access, first_value]
  rfl

end Proofs.BeeKEM.Security.Live.Wide.Select.Meter
