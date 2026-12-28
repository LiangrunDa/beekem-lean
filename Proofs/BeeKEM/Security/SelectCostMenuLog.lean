module

public import Proofs.BeeKEM.Security.GeneralSelectAuto
public import Proofs.BeeKEM.Security.SelectCostFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Meter.Log

open Cost (Tick every every_true every_steps someOf someOf_true someOf_steps
  collect collect_value collect_steps scanBound scan_poly ViewBound)

variable {α : Type} {m N p : Nat}

theorem every_value (xs : List α) (f : α → Tick Bool) :
    (every xs f).value = xs.all (fun x ↦ (f x).value) := by
  rw [Bool.eq_iff_iff, every_true, List.all_eq_true]

theorem some_value (xs : List α) (f : α → Tick Bool) :
    (someOf xs f).value = xs.any (fun x ↦ (f x).value) := by
  rw [Bool.eq_iff_iff, someOf_true, List.any_eq_true]

structure Tables (m : Nat) where
  updates : List (User m × Nat)
  joins : List (User m × User m × Nat)
  leaks : List (User m × View)

def records (qs : List (Query (User m))) : Tables m :=
  ⟨Scan.updates qs, Scan.joins qs, Scan.leaks qs⟩

def extract (qs : List (Query (User m))) : Tick (Tables m) :=
  let u := collect (fun z ↦ ⟨match z with
    | .update x i => some (x,i)
    | _ => none, 3⟩) qs
  let a := collect (fun z ↦ ⟨match z with
    | .add y x i => some (y,x,i)
    | _ => none, 4⟩) qs
  let s := collect (fun z ↦ ⟨match z with
    | .compromise x v => some (x,v)
    | _ => none, 3⟩) qs
  ⟨⟨u.value,a.value,s.value⟩, u.steps + a.steps + s.steps + 1⟩

theorem extract_value (qs : List (Query (User m))) : (extract qs).value = records qs := by
  simp only [extract, collect_value, records, Scan.updates, Scan.joins, Scan.leaks]
  congr 2 <;> funext z <;> cases z <;> rfl

def extractBound (N : Nat) := scanBound N 3 + scanBound N 4 + scanBound N 3 + 1

theorem extract_steps {qs : List (Query (User m))} (len : qs.length ≤ N) :
    (extract qs).steps ≤ extractBound N := by
  apply Nat.add_le_add_right _ 1
  exact Nat.add_le_add (Nat.add_le_add (collect_steps len fun _ _ ↦ le_rfl)
    (collect_steps len fun _ _ ↦ le_rfl)) (collect_steps len fun _ _ ↦ le_rfl)

theorem extract_poly {N : Nat → Nat} (pn : PolyBound N) :
    PolyBound (fun z ↦ extractBound (N z)) :=
  let p := scan_poly pn (PolyBound.const 3)
  ((p.add (scan_poly pn (PolyBound.const 4))).add p).add (PolyBound.const 1)

structure Fits (r : Tables m) (N : Nat) : Prop where
  updates : r.updates.length ≤ N
  joins : r.joins.length ≤ N
  leaks : r.leaks.length ≤ N
  view : ∀ z ∈ r.leaks, z.2.card ≤ N

theorem fits {qs : List (Query (User m))} (len : qs.length ≤ N) (views : ViewBound qs N) :
    Fits (records qs) N := by
  refine ⟨(List.length_filterMap_le _ _).trans len, (List.length_filterMap_le _ _).trans len,
    (List.length_filterMap_le _ _).trans len, ?_⟩
  rintro ⟨x,s⟩ h
  exact views x s (Scan.mem_leaks.mp h)

def marked (s : View) (f : Nat → Tick Bool) : Tick (List Nat) :=
  let r := collect (fun i ↦
    let b := f i
    ⟨if b.value then some i else none, b.steps + 2⟩) (s.sort (· ≤ ·))
  ⟨r.value, r.steps + 1⟩

theorem marked_value (s : View) (f : Nat → Tick Bool) :
    (marked s f).value = (s.sort (· ≤ ·)).filter fun i ↦ (f i).value := by
  simp only [marked, collect_value]
  induction s.sort (· ≤ ·) with
  | nil => rfl
  | cons i is ih =>
    simp only [List.filterMap_cons, List.filter_cons, ih]
    cases (f i).value <;> rfl

theorem marked_mem (s : View) (f : Nat → Tick Bool) (i : Nat) :
    i ∈ (marked s f).value.toFinset ↔ i ∈ s ∧ (f i).value = true := by
  rw [List.mem_toFinset, marked_value, List.mem_filter, Finset.mem_sort]

theorem marked_card (s : View) (f : Nat → Tick Bool) :
    (marked s f).value.length = (marked s f).value.toFinset.card := by
  rw [marked_value, List.toFinset_card_of_nodup ((s.sort_nodup _).filter _)]

theorem marked_length (s : View) (f : Nat → Tick Bool) :
    (marked s f).value.length ≤ s.card := by
  rw [marked_value]
  exact (List.length_filter_le _ _).trans (by simp)

theorem marked_steps {s : View} {f : Nat → Tick Bool} (len : s.card ≤ N)
    (each : ∀ i, (f i).steps ≤ p) : (marked s f).steps ≤ scanBound N (p+2) + 1 :=
  Nat.add_le_add_right (collect_steps (by simpa using len)
    (fun i _ ↦ Nat.add_le_add_right (each i) 2)) 1

def maximum : List Nat → Tick Nat
  | [] => ⟨0, 1⟩
  | i :: is =>
    let a := maximum is
    ⟨max i a.value, a.steps + 3⟩

theorem maximum_value (xs : List Nat) : (maximum xs).value = xs.toFinset.sup id := by
  induction xs with
  | nil => rfl
  | cons _ _ ih =>
    simp only [maximum, ih, List.toFinset_cons, Finset.sup_insert]
    rfl

theorem maximum_steps (xs : List Nat) : (maximum xs).steps ≤ xs.length * 3 + 1 := by
  induction xs with
  | nil => exact le_rfl
  | cons i xs ih =>
    simp only [maximum, List.length_cons]
    omega

end Proofs.BeeKEM.Security.Live.Wide.Select.Meter.Log
