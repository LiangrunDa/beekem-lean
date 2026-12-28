module

public import Proofs.BeeKEMVariants.D1.Machine.PoolCost

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Pool

variable {U V : Type} {s : State U V} {n i j : ℕ} {x y : U} {u v : V}

variable [DecidableEq U] {xs : List (U × V)}

def fill (s : State U V) : List (U × V) → State U V
  | [] => s
  | (x,v) :: rows => fill (add s x v) rows

def rebuild (s : State U V) (xs : List (U × V)) := fill (reset s) xs

def fillCode : List (U × V) → Op U V Unit
  | [] => .done ()
  | (x,v) :: rows => .seq (addCode x v) (fillCode rows)

def rebuildCode (xs : List (U × V)) : Op U V Unit := .seq clearCode (fillCode xs)

def Absent (s : State U V) (xs : List (U × V)) :=
  ∀ e ∈ xs, locate s e.1 = none

omit [DecidableEq U] in
theorem Valid.fresh_rows (ok : Valid s n) (xs : List (U × V)) : Absent (reset s) xs :=
  fun e _ ↦ ok.reset_locate e.1

theorem Absent.tail (a : Absent s ((x,v) :: xs))
    (nd : (((x,v) :: xs).map Prod.fst).Nodup) : Absent (add s x v) xs := by
  intro e he
  have ne : e.1 ≠ x := by
    intro eq
    exact (List.nodup_cons.mp nd).1 (List.mem_map.mpr ⟨e,he,eq⟩)
  exact (putAt_away _ _ _ ne).trans (a e (List.mem_cons_of_mem _ he))

theorem Valid.fill_ok (ok : Valid s n) (nd : (xs.map Prod.fst).Nodup)
    (a : Absent s xs) :
    Valid (fill s xs) (n + xs.length) ∧
    (fill s xs).h.cap = max s.h.cap (n + xs.length) ∧
    Runs (fillCode xs) s (fill s xs) () (2*xs.length) (3*xs.length) := by
  induction xs generalizing s n with
  | nil =>
    exact ⟨ok,(max_eq_left ok.le).symm,.done⟩
  | cons e xs ih =>
    obtain ⟨x,v⟩ := e
    have new : locate s x = none := a (x,v) (by simp)
    obtain ⟨valid,cap,run⟩ := ih (ok.add_ok new v) (List.nodup_cons.mp nd).2 (a.tail nd)
    simp only [fill,List.length_cons,fillCode]
    refine ⟨by rw [show n+(xs.length+1) = n+1+xs.length by omega]; exact valid,?_,?_⟩
    · rw [cap,ok.add_cap]
      omega
    · rw [show 2*(xs.length+1) = 2+2*xs.length by omega,
        show 3*(xs.length+1) = 3+3*xs.length by omega]
      exact .seq (add_cost ok x v) run

theorem Valid.read_fill (ok : Valid s n) (nd : (xs.map Prod.fst).Nodup)
    (a : Absent s xs) (x : U) (v : V) :
    read (fill s xs) x = some v ↔ (x,v) ∈ xs ∨ read s x = some v := by
  induction xs generalizing s n with
  | nil => simp [fill]
  | cons e xs ih =>
    obtain ⟨y,w⟩ := e
    have new : locate s y = none := a (y,w) (by simp)
    rw [fill,ih (ok.add_ok new w) (List.nodup_cons.mp nd).2 (a.tail nd),
      read_add ok,List.mem_cons]
    by_cases same : x = y
    · subst x
      simp [(ok.locate_none y).mp new,eq_comm,or_comm]
    · simp [same]

theorem Valid.rebuild_ok (ok : Valid s n) (nd : (xs.map Prod.fst).Nodup) :
    Valid (rebuild s xs) xs.length := by
  simpa only [rebuild,Nat.zero_add] using (ok.reset_ok.fill_ok nd (ok.fresh_rows xs)).1

theorem Valid.rebuild_cap (ok : Valid s n) (nd : (xs.map Prod.fst).Nodup) :
    (rebuild s xs).h.cap = max s.h.cap xs.length := by
  simpa only [rebuild,reset,Nat.zero_add] using (ok.reset_ok.fill_ok nd (ok.fresh_rows xs)).2.1

theorem Valid.rebuild_cost (ok : Valid s n) (nd : (xs.map Prod.fst).Nodup) :
    Runs (rebuildCode xs) s (rebuild s xs) () (1+2*xs.length) (1+3*xs.length) :=
  .seq (clear_cost s) (ok.reset_ok.fill_ok nd (ok.fresh_rows xs)).2.2

theorem Valid.read_rebuild (ok : Valid s n) (nd : (xs.map Prod.fst).Nodup)
    (x : U) (v : V) :
    read (rebuild s xs) x = some v ↔ (x,v) ∈ xs := by
  rw [rebuild,ok.reset_ok.read_fill nd (ok.fresh_rows xs),ok.reset_read]
  simp

theorem fill_epoch (s : State U V) (xs : List (U × V)) :
    (fill s xs).h.epoch = s.h.epoch := by
  induction xs generalizing s with
  | nil => rfl
  | cons e xs ih => exact ih (add s e.1 e.2)

theorem rebuild_epoch (s : State U V) (xs : List (U × V)) :
    (rebuild s xs).h.epoch = s.h.epoch+1 := fill_epoch (reset s) xs

theorem old_ref_invalid (s : State U V) (xs : List (U × V)) (e : Ref)
    (old : e.epoch ≤ s.h.epoch) :
    e.atEpoch (rebuild s xs).h.epoch = none := by
  rw [rebuild_epoch]
  exact ite_eq_right (Nat.ne_of_lt (Nat.lt_succ_of_le old))

inductive History : State U V → ℕ → ℕ → Prop where
  | start : History empty 0 0
  | insert {s n peak x v} (past : History s n peak) (fresh : locate s x = none) :
      History (add s x v) (n+1) (max peak (n+1))
  | drop {s n peak x} (past : History s n peak) :
      History (erase s x) (if (locate s x).isSome then n-1 else n) peak
  | write {s n peak x v} (past : History s n peak) :
      History (replace s x v) n peak
  | invalidate {s n peak} (past : History s n peak) : History (reset s) 0 peak
  | commit {s n peak} {xs : List (U × V)} (past : History s n peak)
      (nd : (xs.map Prod.fst).Nodup) :
      History (rebuild s xs) xs.length (max peak xs.length)

theorem History.exact {peak : ℕ} (run : History s n peak) : Valid s n ∧ s.h.cap = peak := by
  induction run with
  | start => exact ⟨valid_empty,rfl⟩
  | insert _ fresh ih => exact ⟨ih.1.add_ok fresh _,by rw [ih.1.add_cap,ih.2]⟩
  | drop _ ih => exact ⟨ih.1.erase_ok _,by rw [erase_cap,ih.2]⟩
  | write _ ih => exact ⟨ih.1.replace_ok _ _,by rw [replace_header,ih.2]⟩
  | invalidate _ ih => exact ⟨ih.1.reset_ok,ih.2⟩
  | commit _ nd ih => exact ⟨ih.1.rebuild_ok nd,by rw [ih.1.rebuild_cap nd,ih.2]⟩

end BeeKEMVariants.Dynamic.D1Pool
