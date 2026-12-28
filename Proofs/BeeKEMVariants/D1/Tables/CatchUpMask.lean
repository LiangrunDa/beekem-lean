module

public import Proofs.BeeKEMVariants.D1.Tables.CatchUpMerge

@[expose] public section

namespace BeeKEMVariants.Dynamic.CatchUp
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open HotRoster

variable {M i j : Nat} {g h : Variants.C1.History (Fin M)} {s t : View}
    {x : Fin M} {idx : Range.Index} {is : List Nat}

structure Marks (M : Nat) where
  epoch : Nat
  cell : Fin M → Nat
  upper : ∀ x, cell x ≤ epoch

namespace Marks

def empty (M : Nat) : Marks M := ⟨0,fun _ ↦ 0,fun _ ↦ le_rfl⟩

def beginBatch (m : Marks M) : Marks M :=
  ⟨m.epoch+1,m.cell,fun x ↦ (m.upper x).trans (Nat.le_succ _)⟩

def hit (m : Marks M) (x : Fin M) : Bool := decide (m.cell x = m.epoch)

def put (m : Marks M) (x : Fin M) : Marks M :=
  ⟨m.epoch,Function.update m.cell x m.epoch,by
    intro y
    by_cases eq : y = x
    · rw [eq,Function.update_self]
    rw [Function.update_of_ne eq]
    exact m.upper _⟩

theorem hit_begin (m : Marks M) (x : Fin M) : m.beginBatch.hit x = false := by
  rw [hit,decide_eq_false_iff_not]
  exact Nat.ne_of_lt (Nat.lt_succ_of_le (m.upper x))

theorem hit_put (m : Marks M) (x y : Fin M) :
    (m.put x).hit y = true ↔ y = x ∨ m.hit y = true := by
  by_cases eq : y = x
  · simp [hit,put,eq]
  simp [hit,put,eq]

end Marks

structure Buffer (M : Nat) where
  cap : Nat
  gone : Marks M
  pending : List (Key M)

def start (m : Marks M) (n : Nat) : Buffer M := ⟨n,m.beginBatch,[]⟩

def Buffer.pass (z : Buffer M) (k : Key M) :=
  decide (stamp k ≤ z.cap) && !(z.gone.hit (user k))

def Buffer.push (z : Buffer M) (a : Item M) (p : Option (Key M)) : Buffer M :=
  let pending := match p with
    | none => z.pending
    | some k => if z.pass k then k::z.pending else z.pending
  let gone := match Boundary.target a.event with
    | none => z.gone
    | some x => z.gone.put x
  ⟨if a.event.structural then min a.past z.cap else z.cap,gone,pending⟩

structure Models (b : Batch M) (z : Buffer M) : Prop where
  cap : z.cap = b.cap
  gone : ∀ x, z.gone.hit x = true ↔ x ∈ b.gone
  pending : z.pending.toFinset = b.fresh

variable {b : Batch M} {z : Buffer M}

theorem models_start (m : Marks M) (n : Nat) : Models ⟨n,∅,∅⟩ (start m n) := by
  refine ⟨rfl,fun x ↦ ?_,rfl⟩
  simp [start,Marks.hit_begin]

theorem Models.pass (ok : Models b z) (k : Key M) : z.pass k = true ↔ b.allows k := by
  have neg (a : Bool) : (!a) = true ↔ ¬ a = true := by cases a <;> decide
  simp only [Buffer.pass,Bool.and_eq_true,decide_eq_true_eq,neg,ok.gone,ok.cap,Batch.allows]

theorem Models.push (ok : Models b z) (a : Item M) (p : Option (Key M)) :
    Models (b.prepend a p) (z.push a p) := by
  constructor
  · simp [Buffer.push,Batch.prepend,ok.cap]
  · intro x
    cases eq : Boundary.target a.event <;>
      simp [Buffer.push,Batch.prepend,eq,Marks.hit_put,ok.gone]
  · cases p with
    | none => exact ok.pending
    | some k =>
      by_cases h : b.allows k
      · have yes := (ok.pass k).mpr h
        simp [Buffer.push,Batch.prepend,yes,h,ok.pending]
      have no := Bool.eq_false_iff.mpr (mt (ok.pass k).mp h)
      simp [Buffer.push,Batch.prepend,no,h,ok.pending]

theorem Buffer.push_length (z : Buffer M) (a : Item M) (p : Option (Key M)) :
    (z.push a p).pending.length ≤ z.pending.length + 1 := by
  cases p <;> simp only [push]
  · exact Nat.le_succ _
  split <;> simp

theorem Buffer.push_epoch (z : Buffer M) (a : Item M) (p : Option (Key M)) :
    (z.push a p).gone.epoch = z.gone.epoch := by
  cases eq : Boundary.target a.event <;> simp [push,eq,Marks.put]

theorem Buffer.push_untouched (z : Buffer M) (a : Item M) (p : Option (Key M))
    (x : Fin M) (safe : Boundary.target a.event ≠ some x) :
    (z.push a p).gone.cell x = z.gone.cell x := by
  cases eq : Boundary.target a.event with
  | none => simp [push,eq]
  | some y =>
    have ne : x ≠ y := fun e ↦ safe (by rw [e,eq])
    simp [push,eq,Marks.put,Function.update_of_ne ne]

end BeeKEMVariants.Dynamic.CatchUp
