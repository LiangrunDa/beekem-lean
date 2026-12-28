module

public import Proofs.BeeKEMVariants.D1.Index.RangeStorage

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.Range.Program

open Expr Index

abbrev Edit := Nat × Nat

def flat (s : Index) : Bank := fun a ↦ Lane.view s (Lane.ofNumber (a % 6)) (a / 6)

def column (ram : Bank) (f : Lane) : Bank := fun i ↦ ram (address f i)

theorem column_flat (s : Index) (f : Lane) : column (flat s) f = Lane.view s f := by
  funext i
  simp only [column, flat, address_row, address_lane]

theorem column_ext {a b : Bank} (eq : ∀ f, column a f = column b f) : a = b := by
  funext j
  have h : (Lane.ofNumber (j % 6)).number = j % 6 := by
    have cap : j % 6 < 6 := Nat.mod_lt _ (by decide)
    generalize j % 6 = k at *
    match k with
    | 0 | 1 | 2 | 3 | 4 | 5 => rfl
    | _ + 6 => omega
  have slot : address (Lane.ofNumber (j % 6)) (j / 6) = j := by
    unfold address
    omega
  have hit := congrFun (eq (Lane.ofNumber (j % 6))) (j / 6)
  simpa only [column, slot] using hit

def applyEdits (ram : Bank) : List Edit → Bank
  | [] => ram
  | (a, v) :: ds => applyEdits (put ram a v) ds

theorem applyEdits_append (ram : Bank) (ds es : List Edit) :
    applyEdits ram (ds ++ es) = applyEdits (applyEdits ram ds) es := by
  induction ds generalizing ram with
  | nil => rfl
  | cons d ds ih => exact ih _

def Write.emit (s : Index) (x : Nat) (f : Lane) (w : Write) : List Edit :=
  if w.enable.eval s x then [(address f (w.addr.eval s x), w.value.eval s x)] else []

theorem Write.emit_length (s : Index) (x : Nat) (f : Lane) (w : Write) :
    (w.emit s x f).length ≤ 1 := by
  unfold emit
  split <;> simp

theorem Write.emit_column (s : Index) (x : Nat) (f g : Lane) (w : Write) (ram : Bank) :
    column (applyEdits ram (w.emit s x f)) g =
      if f = g then w.run s x (column ram g) else column ram g := by
  unfold emit run
  by_cases en : w.enable.eval s x = true
  · rw [ite_eq_left en, ite_eq_left en]
    funext j
    split
    · rename_i eq
      subst f
      by_cases hit : j = w.addr.eval s x
      · rw [hit, put_here]
        exact put_here _ _ _
      · rw [put_other hit]
        exact put_other (fun e ↦ hit (address_unique e).1) _ _
    · rename_i diff
      exact put_other (fun e ↦ diff (address_unique e).2.symm) _ _
  · rw [ite_eq_right en, ite_eq_right en]
    split <;> rfl

def Batch.edits (s : Index) (x : Nat) (a : Batch) : List Edit :=
  a.logs.emit s x .logs ++ a.owner.emit s x .owner ++ a.starts.emit s x .starts ++
  a.masks.emit s x .masks ++ a.mins.emit s x .mins ++ a.prev.emit s x .tab ++ a.last.emit s x .tab

theorem Batch.edits_length (s : Index) (x : Nat) (a : Batch) :
    (a.edits s x).length ≤ 7 := by
  have := a.logs.emit_length s x .logs
  have := a.owner.emit_length s x .owner
  have := a.starts.emit_length s x .starts
  have := a.masks.emit_length s x .masks
  have := a.mins.emit_length s x .mins
  have := a.prev.emit_length s x .tab
  have := a.last.emit_length s x .tab
  simp only [edits, List.length_append]
  omega

theorem run_edits (s : Index) (x : Nat) (a : Batch) :
    applyEdits (flat s) (a.edits s x) = flat (a.run s x) := by
  apply column_ext
  intro f
  simp only [Batch.edits, applyEdits_append, Write.emit_column, column_flat]
  cases f <;> rfl

theorem append_edits (s : Index) (x : Nat) :
    applyEdits (flat s) (append.edits s x) = flat (s.push x) := by
  rw [run_edits, append_eq]

def EditsFit (m w : Nat) (ds : List Edit) : Prop :=
  ∀ d ∈ ds, d.1 < 6*m ∧ d.2 < 2^w

theorem EditsFit.join {m w : Nat} {ds es : List Edit} (h : EditsFit m w ds)
    (k : EditsFit m w es) : EditsFit m w (ds ++ es) := by
  intro d hd
  exact (List.mem_append.mp hd).elim (h d) (k d)

theorem Write.Safe.emit_fit {s : Index} {x m w : Nat} {a : Write}
    (safe : a.Safe s x m) (mem : Memory s m) (cap : Capacity m w) (input : x < 2^w) (f : Lane) :
    EditsFit m w (a.emit s x f) := by
  intro d hd
  unfold emit at hd
  split at hd
  · rename_i en
    have eq := List.mem_singleton.mp hd
    rw [eq]
    exact ⟨(safe.address_bounds cap en f).1,
      Visit.word mem cap input .root (safe.2 en).2.2⟩
  · exact False.elim (List.not_mem_nil hd)

theorem Batch.Safe.edits_fit {s : Index} {x m w : Nat} {a : Batch}
    (safe : a.Safe s x m) (mem : Memory s m) (cap : Capacity m w) (input : x < 2^w) :
    EditsFit m w (a.edits s x) := by
  unfold edits
  repeat' apply EditsFit.join
  · exact safe.logs.emit_fit mem cap input _
  · exact safe.owner.emit_fit mem cap input _
  · exact safe.starts.emit_fit mem cap input _
  · exact safe.masks.emit_fit mem cap input _
  · exact safe.mins.emit_fit mem cap input _
  · exact safe.prev.emit_fit mem cap input _
  · exact safe.last.emit_fit mem cap input _

def journal (ram : Bank) (saved : List Edit) : List Edit → List Edit
  | [] => saved
  | (a, v) :: ds => journal (put ram a v) ((a, ram a) :: saved) ds

theorem journal_length (ram : Bank) (saved ds : List Edit) :
    (journal ram saved ds).length = ds.length + saved.length := by
  induction ds generalizing ram saved with
  | nil => simp [journal]
  | cons d ds ih =>
    simp only [journal, ih, List.length_cons]
    omega

theorem put_restore (ram : Bank) (a v : Nat) : put (put ram a v) a (ram a) = ram := by
  funext j
  by_cases hit : j = a
  · rw [hit, put_here]
  · rw [put_other hit, put_other hit]

theorem undo (ram : Bank) (saved ds : List Edit) :
    applyEdits (applyEdits ram ds) (journal ram saved ds) = applyEdits ram saved := by
  induction ds generalizing ram saved with
  | nil => rfl
  | cons d ds ih =>
    rw [applyEdits, journal, ih, applyEdits, put_restore]

theorem rollback (s : Index) (x : Nat) (saved : List Edit) :
    let log := journal (flat s) saved (append.edits s x)
    log.length ≤ 7 + saved.length ∧
      applyEdits (flat (s.push x)) log = applyEdits (flat s) saved := by
  dsimp only
  constructor
  · rw [journal_length]
    exact Nat.add_le_add_right (append.edits_length _ _) _
  · rw [← append_edits, undo]

end Proofs.BeeKEM.Variants.C1.Range.Program
