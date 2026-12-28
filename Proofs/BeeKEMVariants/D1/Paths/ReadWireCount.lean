module

public import Proofs.BeeKEMVariants.D1.Paths.ReadWireUniform

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1ReadWire
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Heap Birth Stage Roster
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open D1Access D1Traverse D1Wire
variable {α β γ : Type} {Q M : ℕ} {fn : Word → Read M} {xs ys : List Word}

structure Counted (α : Type) where
  value : Option α
  steps : ℕ
  calls : ℕ

def Counted.next (r : Counted α) (job : α → Counted β) : Counted β :=
  match r.value with
  | none => ⟨none,r.steps,r.calls⟩
  | some a =>
    let t := job a
    ⟨t.value,r.steps+t.steps,r.calls+t.calls⟩

def Counted.change (r : Counted α) (f : α → β) : Counted β :=
  ⟨r.value.map f,r.steps,r.calls⟩

def takeOne (fn : Word → Read M) (w : Word) : Counted (Named M Word Word) :=
  let r := fn w
  ⟨r.message,r.ticks,r.checks⟩

def takeBatch (fn : Word → Read M) : List Word → Counted (List (Named M Word Word))
  | [] => ⟨some [],0,0⟩
  | w::ws => (takeOne fn w).next fun msg ↦ (takeBatch fn ws).change (msg :: ·)

def addBatch (x : Fin M) (pos : 0 < Q) (k : ℕ) (fn : Word → Read M)
    (a : Counted (Station Q M Word β Word)) (b : Batch M β) :=
  a.next fun s ↦
    (takeBatch fn b.frames).change fun ms ↦ advance s x pos k ms b.key

def monitor (x : Fin M) (pos : 0 < Q) (k : ℕ) (fn : Word → Read M) (bs : List (Batch M β)) :=
  bs.foldl (addBatch x pos k fn) ⟨some (empty Q M β),0,0⟩

theorem Counted.next_value (a : Counted α) (job : α → Counted β) :
    (a.next job).value = a.value.bind fun v ↦ (job v).value := by
  rw [next]
  cases a.value <;> rfl

theorem takeBatch_eq (fn : Word → Read M) (xs : List Word) :
    (takeBatch fn xs).value = xs.mapM (fun w ↦ (fn w).message) := by
  induction xs with
  | nil => rfl
  | cons w tail ih =>
    rw [takeBatch,Counted.next_value,List.mapM_cons]
    simp only [Counted.change,ih,takeOne]
    cases (fn w).message with
    | none => rfl
    | some msg =>
      cases tail.mapM (fun t ↦ (fn t).message) <;> rfl

theorem monitor_eq (x : Fin M) (pos : 0 < Q) (k : ℕ) (fn : Word → Read M)
    (bs : List (Batch M β)) :
    (monitor x pos k fn bs).value = load x pos k (fun w ↦ (fn w).message) bs := by
  induction bs using List.reverseRecOn with
  | nil => rfl
  | append_singleton bs b ih =>
    dsimp only [monitor,load] at *
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil,List.foldl_append,
      List.foldl_cons,List.foldl_nil,addBatch,Counted.next_value,ih]
    simp only [extend,Counted.change,takeBatch_eq]

end BeeKEMVariants.Dynamic.D1ReadWire
