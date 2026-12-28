module

public import Proofs.BeeKEMVariants.D1.Machine.Ring

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Ring

open Proofs.BeeKEM

variable {A : Type} {k n d i j : ℕ}

structure Pointer where
  serial : ℕ
  slot : ℕ

def ticket (s : State A) : Pointer := ⟨s.head.count,s.head.cursor⟩

def point (k : ℕ) (s : State A) (j : ℕ) : Pointer :=
  ⟨j,s.head.slot k (s.head.count - 1 - j)⟩

def fresh (k : ℕ) (h : Header) (j : ℕ) : Prop :=
  j < h.count ∧ h.count - 1 - j < k

instance (k : ℕ) (h : Header) (j : ℕ) : Decidable (fresh k h j) :=
  inferInstanceAs (Decidable (_ ∧ _))

def deref (k : ℕ) (s : State A) (q : Pointer) : Option A :=
  if fresh k s.head q.serial ∧ q.slot < s.head.width k then
    (s.cells q.slot).bind fun a ↦ if a.1 = q.serial then some a.2 else none
  else none

def fetch (k : ℕ) (s : State A) (j : ℕ) := deref k s (point k s j)

def byAge (k : ℕ) (s : State A) (d : ℕ) : Option A :=
  if d < s.head.width k then fetch k s (s.head.count-1-d) else none

variable {s : State A} {xs : List A}

theorem Valid.fetch_eq (ok : Valid k s xs) (j : ℕ) :
    fetch k s j =
      if j < xs.length ∧ xs.length-1-j < k then xs[xs.length-1-j]? else none := by
  simp only [fetch,deref,point,fresh,ok.length]
  by_cases live : j < xs.length ∧ xs.length-1-j < k
  · have hd : xs.length-1-j < xs.length := by omega
    have hi : xs.length-1-j < s.head.width k := by
      rw [Header.width,ok.length]
      omega
    rw [ite_eq_left ⟨live,ok.shape.slot_lt hi⟩,ok.inside _ hd live.2,
      ite_eq_left live,List.getElem?_eq_getElem hd]
    simp [show xs.length-1-(xs.length-1-j) = j by omega]
  simp [live]

theorem Valid.deref_eq (ok : Valid k s xs) (q : Pointer) :
    deref k s q =
      if q.slot = (point k s q.serial).slot then fetch k s q.serial else none := by
  by_cases same : q.slot = (point k s q.serial).slot
  · rw [ite_eq_left same]
    have eq : q = point k s q.serial := by cases q; exact congrArg (Pointer.mk _) same
    exact congrArg (deref k s) eq
  rw [ite_eq_right same,deref]
  split
  · cases hit : s.cells q.slot with
    | none => rfl
    | some entry =>
      obtain ⟨j,v⟩ := entry
      have ne : j ≠ q.serial := by
        rintro rfl
        exact same (ok.expired_gone hit).2.2
      simp [ne]
  rfl

theorem Valid.byAge_eq (ok : Valid k s xs) (d : ℕ) :
    byAge k s d = (xs.take k)[d]? := by
  rw [byAge,List.getElem?_take,Header.width,ok.length]
  by_cases h : d < min xs.length k
  · rw [ite_eq_left h,ok.fetch_eq,ite_eq_left (by omega),
      show xs.length-1-(xs.length-1-d) = d by omega,ite_eq_left (by omega)]
  rw [ite_eq_right h]
  split
  · exact (List.getElem?_eq_none (by omega)).symm
  rfl

def Routed (k : ℕ) (s : State A) (q : Pointer) : Prop :=
  q.serial < s.head.count ∧ (fresh k s.head q.serial → q = point k s q.serial)

theorem Valid.ticket_ok (ok : Valid k s xs) (v : A) :
    Routed k (push k s v) (ticket s) := by
  refine ⟨Nat.lt_succ_self _,?_⟩
  intro keep
  have pos := Nat.zero_lt_of_lt keep.2
  change Pointer.mk s.head.count s.head.cursor = Pointer.mk s.head.count
    ((s.head.inc k).slot k (s.head.count+1-1-s.head.count))
  rw [Nat.add_sub_cancel,Nat.sub_self,ok.shape.youngest pos]

variable {q : Pointer}

theorem Routed.next (bound : Routed k s q) (shape : s.head.good k) (v : A) :
    Routed k (push k s v) q := by
  obtain ⟨lt,valid⟩ := bound
  refine ⟨Nat.lt_succ_of_lt lt,?_⟩
  intro now
  have recent : (s.head.count+1)-1-q.serial < k := now.2
  have eq : s.head.count+1-1-q.serial = s.head.count-1-q.serial+1 := by omega
  have inside : s.head.count-1-q.serial+1 < (s.head.inc k).width k := by
    simp only [Header.width,Header.inc]
    omega
  have old := valid ⟨lt,by omega⟩
  change q = ⟨q.serial,(s.head.inc k).slot k (s.head.count+1-1-q.serial)⟩
  rw [eq,(shape.shift inside).2.1]
  exact old

theorem Routed.read (route : Routed k s q) : deref k s q = fetch k s q.serial := by
  by_cases live : fresh k s.head q.serial
  · exact congrArg (deref k s) (route.2 live)
  simp [deref,fetch,point,live]

theorem stale (q : Pointer) (out : k ≤ s.head.count-1-q.serial) : deref k s q = none := by
  rw [deref,ite_eq_right (fun h ↦ (not_lt_of_ge out) h.1.2)]

theorem zero_window (s : State A) (q : Pointer) : deref 0 s q = none := stale q (Nat.zero_le _)

def exportFrom (k : ℕ) (s : State A) (d : ℕ) : ℕ → List A
  | 0 => []
  | n+1 =>
    let rest := exportFrom k s (d+1) n
    match byAge k s d with
    | none => rest
    | some v => v :: rest

def snapshot (k : ℕ) (s : State A) := exportFrom k s 0 (s.head.width k)

theorem Valid.export_eq (ok : Valid k s xs) (hd : d+n = (xs.take k).length) :
    exportFrom k s d n = (xs.take k).drop d := by
  induction n generalizing d with
  | zero =>
    rw [exportFrom,List.drop_eq_nil_of_le (by omega)]
  | succ n ih =>
    have lt : d < (xs.take k).length := by omega
    rw [exportFrom,ok.byAge_eq,List.getElem?_eq_getElem lt,List.drop_eq_getElem_cons lt]
    exact congrArg (_ :: ·) (ih (by omega))

theorem Valid.snapshot_eq (ok : Valid k s xs) : snapshot k s = xs.take k := by
  rw [snapshot,ok.export_eq]
  · rfl
  · simp [Header.width,ok.length,min_comm]

end BeeKEMVariants.Dynamic.D1Ring
