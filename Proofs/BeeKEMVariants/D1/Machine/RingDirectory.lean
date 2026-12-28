module

public import Proofs.BeeKEMVariants.D1.Machine.RingCost

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Ring

open Proofs.BeeKEM

variable {A : Type} {k n d i j : ℕ}

structure Book (A : Type) where
  ring : State (ℕ × A)
  mark : ℕ → Option Pointer

def initial : Book A := ⟨empty,fun _ ↦ none⟩

def record (k : ℕ) (s : Book A) (j : ℕ) (v : A) : Book A :=
  ⟨push k s.ring (j,v),Function.update s.mark j (some (ticket s.ring))⟩

def lookup (k : ℕ) (s : Book A) (j : ℕ) : Option A :=
  ((s.mark j).bind (deref k s.ring)).map Prod.snd

def serial : List (ℕ × A) → ℕ → Option ℕ
  | [] => fun _ ↦ none
  | (j,_)::xs => Function.update (serial xs) j (some xs.length)

def fromSerial (xs : List (ℕ × A)) (k i : ℕ) : Option (ℕ × A) :=
  if i < xs.length ∧ xs.length-1-i < k then xs[xs.length-1-i]? else none

variable {s : Book A} {xs : List (ℕ × A)} {q : Pointer}

structure Ready (k : ℕ) (s : Book A) (xs : List (ℕ × A)) : Prop where
  valid : Valid k s.ring xs
  stamp : ∀ j, (s.mark j).map Pointer.serial = serial xs j
  routed : ∀ j q, s.mark j = some q → Routed k s.ring q

theorem ready_initial (k : ℕ) : Ready k (initial : Book A) [] :=
  ⟨valid_empty _,fun _ ↦ rfl,fun _ _ h ↦ by contradiction⟩

theorem Ready.record_ok (ok : Ready k s xs) (j : ℕ) (v : A) :
    Ready k (record k s j v) ((j,v)::xs) := by
  refine ⟨ok.valid.push_ok _,?_,?_⟩
  · intro i
    by_cases same : i = j
    · subst i
      simp [record,ticket,serial,ok.valid.length]
    · simp [record,serial,same,ok.stamp]
  · intro i q hit
    by_cases same : i = j
    · subst i
      simp [record] at hit
      rw [← hit]
      exact ok.valid.ticket_ok _
    · simp [record,same] at hit
      exact (ok.routed _ _ hit).next ok.valid.shape _

theorem serial_lt (h : serial xs j = some i) : i < xs.length := by
  induction xs with
  | nil => simp [serial] at h
  | cons a tail ih =>
    rcases a with ⟨a,v⟩
    by_cases same : j = a
    · simp [serial,same] at h
      simp [←h]
    · simp [serial,same] at h
      exact Nat.lt_succ_of_lt (ih h)

theorem serial_mem (xs : List (ℕ × A)) (j : ℕ) :
    (serial xs j).isSome ↔ j ∈ xs.map Prod.fst := by
  induction xs with
  | nil => simp [serial]
  | cons a tail ih =>
    rcases a with ⟨a,v⟩
    by_cases same : j = a <;> simp [serial,same,ih]

theorem serial_lookup (xs : List (ℕ × A)) (k j : ℕ) :
    ((serial xs j).bind (fromSerial xs k)).map Prod.snd = (xs.take k).lookup j := by
  induction xs generalizing k with
  | nil => simp [serial]
  | cons a tail ih =>
    rcases a with ⟨a,v⟩
    cases k with
    | zero =>
      cases h : serial ((a,v)::tail) j <;> simp [fromSerial]
    | succ k =>
      by_cases same : j = a
      · subst j
        simp [serial,fromSerial]
      · simp only [List.take_succ_cons,List.lookup_cons,serial,Function.update_of_ne same]
        rw [← ih]
        cases h : serial tail j with
        | none => simp [beq_eq_false_iff_ne.mpr same]
        | some i =>
          have lt := serial_lt h
          have e : tail.length-i = tail.length-1-i+1 := by omega
          simp [beq_eq_false_iff_ne.mpr same,fromSerial,e,lt,Nat.lt_succ_of_lt lt]

theorem Ready.support (ok : Ready k s xs) (j : ℕ) :
    (s.mark j).isSome ↔ j ∈ xs.map Prod.fst := by
  rw [←serial_mem,←ok.stamp]
  simp

theorem Ready.lookup_eq (ok : Ready k s xs) (j : ℕ) :
    lookup k s j = (xs.take k).lookup j := by
  rw [←serial_lookup,←ok.stamp,lookup]
  cases hit : s.mark j with
  | none => rfl
  | some q =>
    simp only [Option.bind_some,Option.map_some,(ok.routed _ _ hit).read,ok.valid.fetch_eq]
    rfl

theorem Ready.lookup_some_iff (ok : Ready k s xs) (hit : s.mark j = some q) :
    (lookup k s j).isSome ↔ xs.length-1-q.serial < k := by
  have lt : q.serial < xs.length := by
    apply serial_lt (xs := xs) (j := j)
    rw [←ok.stamp,hit]
    rfl
  rw [lookup,hit]
  simp only [Option.bind_some,(ok.routed _ _ hit).read,ok.valid.fetch_eq,lt,true_and]
  rw [List.getElem?_eq_getElem (show xs.length-1-q.serial < xs.length by omega)]
  split <;> simp_all

theorem Ready.encoded {B : Type} (ok : Ready k s xs) (f : A → B) (j : ℕ) :
    (lookup k s j).map f =
    ((xs.take k).map fun e ↦ (e.1,f e.2)).lookup j := by
  rw [ok.lookup_eq]
  generalize xs.take k = ys
  induction ys with
  | nil => rfl
  | cons h t ih =>
    rcases h with ⟨a,v⟩
    simp only [List.map_cons,List.lookup_cons]
    cases j == a
    · exact ih
    rfl

theorem Ready.record_cost (ok : Ready k s xs) (j : ℕ) (v : A) :
    Runs k (register k (j,v)) s.ring (record k s j v).ring ()
      1 (if k=0 then 1 else if k ≤ s.ring.head.count then 3 else 2) ∧
      (record k s j v).mark = Function.update s.mark j (some (ticket s.ring)) :=
  ⟨ok.valid.register_cost _,rfl⟩

theorem lookup_cost (k : ℕ) (s : Book A) (j : ℕ) :
    match s.mark j with
    | none => lookup k s j = none
    | some q => ∃ x, Runs k (pointerCode k q) s.ring s.ring x 2 0 ∧
        lookup k s j = x.map Prod.snd := by
  cases h : s.mark j with
  | none => simp [lookup,h]
  | some q => exact ⟨_,pointer_cost _ _ _,by simp [lookup,h]⟩

end BeeKEMVariants.Dynamic.D1Ring
