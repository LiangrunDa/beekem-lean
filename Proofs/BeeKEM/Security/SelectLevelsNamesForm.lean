module

public import Proofs.BeeKEM.Security.SelectLevelsNamesCompare

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Names

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

variable {f g : Equiv.Perm (User m)} {t r s : Transcript (User m)}
    {c j k k' : Nat} {i a : Slot q} {hh : 0 < h}

abbrev Pos (q : Nat) := Fin (q+2)

abbrev Column (q : Nat) := Option ((Pos q → Bool) × Fin 4)

abbrev Form (q : Nat) :=
  (Pos q → Column q) × (Option (Pos q) → Option (Pos q) → Bool)

def bits (q : Nat) (s : View) : Pos q → Bool := fun j ↦ decide (j.val ∈ s)

def column (i : Slot q) (t : Transcript (User m)) (j : Pos q) : Column q :=
  if j.val ∈ t.dag.atEvent (i.val+1) then some (bits q (t.dag.past j.val),kind (step t j.val))
  else none

def actor (i : Slot q) (t : Transcript (User m)) : Option (Pos q) → User m
  | none => HeaderLog.founder t.dag t.log
  | some j =>
    let u := HeaderLog.founder t.dag t.log
    if j.val ∈ t.dag.atEvent (i.val+1) then person u (step t j.val) else u

def form (i : Slot q) (t : Transcript (User m)) : Form q :=
  (column i t,comparisons (actor i t))

theorem bits_inj {j : Pos q} (eq : bits q (t.dag.past j.val) = bits q (r.dag.past j.val)) :
    t.dag.past j.val = r.dag.past j.val := by
  ext a
  by_cases small : a < q+2
  · have e := congrFun eq ⟨a,small⟩
    simpa only [bits,decide_eq_decide] using e
  exact iff_of_false (fun h ↦ small ((t.dag.ranked h).trans j.isLt))
    (fun h ↦ small ((r.dag.ranked h).trans j.isLt))

theorem parts (eq : column i t = column i r) (mem : j ∈ t.dag.atEvent (i.val+1)) :
    t.dag.past j = r.dag.past j ∧ kind (step t j) = kind (step r j) := by
  have small : j < q+2 := Nat.lt_succ_of_le ((Cone.le_event mem).trans i.isLt)
  have col := congrFun eq ⟨j,small⟩
  simp only [column,ite_eq_left mem] at col
  split at col
  · have pair := Prod.mk.inj (Option.some.inj col)
    exact ⟨bits_inj (j := ⟨j,small⟩) pair.1,pair.2⟩
  contradiction

theorem form_iff : form i t = form i r ↔ alike (i.val+1) t r := by
  simp only [form,Prod.mk.injEq,comparisons_iff]
  constructor
  · rintro ⟨cols,f,users⟩
    have base : f (HeaderLog.founder t.dag t.log) = HeaderLog.founder r.dag r.log := users none
    have past := fun j (mem : j ∈ t.dag.atEvent (i.val+1)) ↦ (parts cols mem).1
    have view : t.dag.atEvent (i.val+1) = r.dag.atEvent (i.val+1) := by
      rw [DAG.atEvent,DAG.atEvent,past _ (mem_insert_self ..)]
    refine ⟨f,base,past,fun j mem ↦ (compare_step base).mpr ⟨(parts cols mem).2,?_⟩⟩
    have small : j < q+2 := Nat.lt_succ_of_le ((Cone.le_event mem).trans i.isLt)
    simpa only [actor,← view,ite_eq_left mem] using users (some ⟨j,small⟩)
  rintro ⟨f,same⟩
  have info := fun j mem ↦ (compare_step same.founder).mp (same.action j mem)
  constructor
  · funext j
    simp only [column,← same.view]
    by_cases mem : j.val ∈ t.dag.atEvent (i.val+1)
    · rw [ite_eq_left mem,ite_eq_left mem,(info _ mem).1,same.graph _ mem]
    rw [ite_eq_right mem,ite_eq_right mem]
  refine ⟨f,?_⟩
  rintro (_|j)
  · exact same.founder
  simp only [actor,← same.view]
  split
  · exact (info _ ‹_›).2
  exact same.founder

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Names
