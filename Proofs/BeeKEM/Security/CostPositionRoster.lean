module

public import Proofs.BeeKEM.Security.CostBase
public import Proofs.BeeKEM.Security.NetworkDepth

@[expose] public section

namespace Proofs.BeeKEM.Security.Cost

variable {U : Type} {P : Suite}

inductive Edit (U : Type) where
  | add (x : U)
  | remove (x : U)
  | update

namespace Edit

def action : Action U P → Edit U
  | .add _ x _ => .add x
  | .remove _ x => .remove x
  | .update .. => .update

def message : Message U P → Edit U
  | .add x _ => .add x
  | .remove x _ => .remove x
  | .update .. => .update

def removed : Edit U → Option U
  | .remove x => some x
  | _ => none

theorem removed_message (m : Message U P) : (message m).removed = m.removed := by
  cases m <;> rfl

variable [DecidableEq U]

theorem send (a : Action U P) (K : Keys P) (t : Tree U P) :
    message (a.send K t) = action a := by
  cases a <;> rfl

end Edit

structure Roster (U : Type) where
  seats : Nat
  members : List U

namespace Roster

variable [DecidableEq U] {r : Roster U} {t : Tree U P}

def initial (u : U) : Roster U := ⟨1, [u]⟩

def erase (r : Roster U) (x : U) : Roster U :=
  ⟨r.seats, r.members.filter (fun u ↦ decide (u ≠ x))⟩

def step (r : Roster U) : Edit U → Roster U
  | .add x => if x ∈ r.members then r else ⟨r.seats + 1, x :: r.members⟩
  | .remove x => r.erase x
  | .update => r

def bulk (r : Roster U) (es : List (Edit U)) : Roster U :=
  (es.filterMap Edit.removed).foldl erase (es.foldl step r)

theorem erase_length (r : Roster U) (x : U) :
    (r.erase x).members.length ≤ r.members.length :=
  List.length_filter_le _ _

theorem step_length (r : Roster U) (e : Edit U) :
    (r.step e).members.length ≤ r.members.length + 1 := by
  cases e with
  | add x => rw [step]; split <;> simp
  | remove x => exact (erase_length _ _).trans (Nat.le_succ _)
  | update => exact Nat.le_succ _

theorem pass_length (r : Roster U) (es : List (Edit U)) :
    (es.foldl step r).members.length ≤ r.members.length + es.length := by
  induction es generalizing r with
  | nil => exact le_rfl
  | cons e es ih =>
    rw [List.foldl_cons, List.length_cons]
    exact (ih _).trans (by have := step_length r e; omega)

theorem trim_length (r : Roster U) (xs : List U) :
    (xs.foldl erase r).members.length ≤ r.members.length := by
  induction xs generalizing r with
  | nil => exact le_rfl
  | cons x xs ih => exact (ih _).trans (erase_length r x)

theorem bulk_length (r : Roster U) (es : List (Edit U)) :
    (r.bulk es).members.length ≤ r.members.length + es.length :=
  (trim_length _ _).trans (pass_length _ _)

structure Tracks (r : Roster U) (t : Tree U P) : Prop where
  count : r.seats = occupied t
  active : ∀ x, x ∈ r.members ↔ t.key x ≠ none

theorem initial_tracks (u : U) (p : P.PK) :
    (initial u).Tracks (Tree.createGroup u p) := by
  refine ⟨rfl, fun x ↦ ?_⟩
  by_cases h : x = u <;> simp [Tree.createGroup, Tree.key, initial, h]

namespace Tracks

theorem erase (h : r.Tracks t) (x : U) : (r.erase x).Tracks (t.removeMember x) := by
  refine ⟨h.count.trans (occupied_remove _ _).symm, fun y ↦ ?_⟩
  by_cases eq : y = x <;> simp [Roster.erase, h.active, Tree.key_remove, eq]

theorem add (h : r.Tracks t) (x : U) (p : P.PK) (fresh : t.key x = none) :
    (r.step (.add x)).Tracks (t.addMember x p) := by
  rw [step, ite_eq_right (fun hx ↦ (h.active x).mp hx fresh)]
  refine ⟨(congrArg Nat.succ h.count).trans (occupied_add _ _ _).symm, fun y ↦ ?_⟩
  by_cases eq : y = x <;> simp [h.active, Tree.key_add _ _ _ _ fresh, eq]

theorem one (h : r.Tracks t) (m : Message U P) :
    (r.step (Edit.message m)).Tracks (Batch.applyOne t m) := by
  cases m with
  | add x p =>
    rw [Batch.applyOne]
    split
    · exact h.add _ _ (by assumption)
    · rename_i present
      rw [Edit.message, step, ite_eq_left ((h.active x).mpr present)]
      exact h
  | remove x => exact h.erase x
  | update x m ds =>
    refine ⟨h.count.trans (occupied_splice _ _ _ _).symm, fun y ↦ ?_⟩
    simp [Batch.applyOne, Edit.message, step, h.active]

theorem pass (h : r.Tracks t) (ms : List (Message U P)) :
    ((ms.map Edit.message).foldl step r).Tracks (Batch.pass t ms) := by
  induction ms generalizing r t with
  | nil => exact h
  | cons m ms ih => exact ih (h.one m)

theorem reorder (h : r.Tracks t) (xs : List U) : r.Tracks (Batch.reorder t xs) := by
  induction xs generalizing t with
  | nil => exact h
  | cons x xs ih =>
    apply ih (t := Batch.reinsert t x)
    refine ⟨?_, fun y ↦ by simpa using h.active y⟩
    unfold Batch.reinsert
    split
    · exact h.count
    · exact h.count.trans (occupied_splice _ _ _ _).symm

theorem reblank (h : r.Tracks t) (xs : List U) :
    (xs.foldl Roster.erase r).Tracks (Batch.reblank t xs) := by
  induction xs generalizing r t with
  | nil => exact h
  | cons x xs ih => exact ih (h.erase x)

theorem finish (h : r.Tracks t) : r.Tracks (Batch.finish t) := by
  refine ⟨?_, fun y ↦ by simpa using h.active y⟩
  rw [h.count]
  unfold Batch.finish
  split <;> rfl

theorem merge (h : r.Tracks t) (ms : List (Message U P)) :
    (r.bulk (ms.map Edit.message)).Tracks (Batch.merge t ms) := by
  have removed : (ms.map Edit.message).filterMap Edit.removed = ms.filterMap Message.removed := by
    simp [List.filterMap_map, Edit.removed_message]
  rw [bulk, removed]
  exact (((h.pass ms).reorder _).reblank _).finish

theorem single (h : r.Tracks t) {a : Action U P} (enabled : a.Enabled t) (K : Keys P) :
    (r.bulk [Edit.action a]).Tracks ((a.send K t).apply t) := by
  cases a with
  | add x y p => exact h.add y p enabled.2
  | remove x y =>
    have idem : (r.erase y).erase y = r.erase y := by
      simp [Roster.erase, List.filter_filter]
    change ((r.erase y).erase y).Tracks (t.removeMember y)
    exact idem.symm ▸ h.erase y
  | update x tape =>
    refine ⟨h.count.trans (occupied_install _ _ _).symm, fun y ↦ ?_⟩
    rw [show r.bulk [Edit.action (.update x tape)] = r from rfl]
    simpa only [Action.send, Message.apply, ne_eq, Tree.key_install_none] using h.active y

end Tracks

variable {α : Type} {q : Nat}

def stage (f : Roster U → α → Roster U) (r : Roster U) : List α → Tick (Roster U)
  | [] => ⟨r, 1⟩
  | a :: rest =>
    let tail := stage f (f r a) rest
    ⟨tail.value, 2 * r.members.length + 4 + tail.steps + 1⟩

omit [DecidableEq U] in
theorem stage_value (f : Roster U → α → Roster U) (r : Roster U) (xs : List α) :
    (stage f r xs).value = xs.foldl f r := by
  induction xs generalizing r <;> simp_all [stage]

omit [DecidableEq U] in
theorem stage_steps {f : Roster U → α → Roster U} {d : Nat}
    (grow : ∀ s x, (f s x).members.length ≤ s.members.length + d)
    {xs : List α} (len : xs.length ≤ q)
    (space : r.members.length + xs.length * d ≤ q + 1) :
    (stage f r xs).steps ≤ scanBound q (2 * (q + 1) + 4) := by
  apply le_trans _ (scan_mono len le_rfl)
  clear len
  induction xs generalizing r with
  | nil => simp [stage, scanBound]
  | cons x xs ih =>
    rw [List.length_cons, Nat.succ_mul] at space
    have tail := ih (r := f r x) (by have := grow r x; omega)
    simp only [stage, List.length_cons, scanBound, Nat.succ_mul] at tail ⊢
    omega

def applyEdits (ops : Nat → Action U P) (r : Roster U) (is : List Nat) : Tick (Roster U) :=
  let es := is.map (fun i ↦ Edit.action (ops i))
  let pass := stage step r es
  let trim := stage erase pass.value (es.filterMap Edit.removed)
  ⟨trim.value, 5 * is.length + 2 + pass.steps + trim.steps⟩

theorem applyEdits_value (ops : Nat → Action U P) (r : Roster U) (is : List Nat) :
    (applyEdits ops r is).value = r.bulk (is.map (fun i ↦ Edit.action (ops i))) := by
  simp [applyEdits, stage_value, bulk]

def editsBound (q : Nat) :=
  let part := scanBound q (2 * (q + 1) + 4)
  5 * q + 2 + part + part

theorem applyEdits_steps (ops : Nat → Action U P) {is : List Nat} (len : is.length ≤ q)
    (space : r.members.length + is.length ≤ q + 1) :
    (applyEdits ops r is).steps ≤ editsBound q := by
  let es := is.map (fun i ↦ Edit.action (ops i))
  have count : es.length = is.length := List.length_map _
  have pre : es.length ≤ q := count.trans_le len
  have first := stage_steps step_length pre (r := r) (by simpa [count] using space)
  have second := stage_steps (d := 0) (f := erase (U := U)) erase_length
    ((List.length_filterMap_le Edit.removed es).trans pre)
    (r := (stage step r es).value) (by
      rw [stage_value, Nat.mul_zero, Nat.add_zero]
      exact (pass_length _ _).trans (by rwa [count]))
  exact Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ len) _) first) second

theorem edits_poly {q : Nat → Nat} (hq : PolyBound q) :
    PolyBound (fun z ↦ editsBound (q z)) :=
  let part := scan_poly hq (((PolyBound.const 2).mul (hq.add (PolyBound.const 1))).add
    (PolyBound.const 4))
  ((((PolyBound.const 5).mul hq).add (PolyBound.const 2)).add part).add part

end Roster

end Proofs.BeeKEM.Security.Cost
