module

public import Proofs.BeeKEMVariants.D1.Index.RangeJournal

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.Range.Program

open Index

def temporary (s : Index) (saved : List Edit) : List Nat → Index × List Edit
  | [] => (s, saved)
  | x :: xs => temporary (append.run s x) (journal (flat s) saved (append.edits s x)) xs

def batchSteps (s : Index) : List Nat → Nat
  | [] => 0
  | x :: xs => append.steps s x + batchSteps (append.run s x) xs

theorem undo_batch (s : Index) (saved : List Edit) (xs : List Nat) :
    let out := temporary s saved xs
    out.1.n = s.n + xs.length ∧
    batchSteps s xs ≤ 478 * xs.length ∧
    out.2.length ≤ 7 * xs.length + saved.length ∧
    applyEdits (flat out.1) out.2 = applyEdits (flat s) saved := by
  induction xs generalizing s saved with
  | nil => simp [temporary, batchSteps]
  | cons x xs ih =>
    have step := rollback s x saved
    have next := ih (s.push x) (journal (flat s) saved (append.edits s x))
    have cost := append_cost s x
    dsimp only at step next
    rw [push_n] at next
    simp only [temporary, batchSteps, List.length_cons, append_eq]
    exact ⟨by omega, by omega, by omega, next.2.2.2.trans step.2⟩

def extraTransfers (saved : List Edit) : Nat := 6 + 6 * saved.length

theorem transaction (s : Index) (xs : List Nat) :
    let out := temporary s [] xs
    applyEdits (flat out.1) out.2 = flat s ∧
    3 + 2 * out.2.length ≤ 3 + 14 * xs.length ∧
    extraTransfers out.2 ≤ 6 + 42 * xs.length := by
  have h := undo_batch s [] xs
  dsimp only [List.length_nil, Nat.add_zero] at h
  dsimp only [extraTransfers]
  exact ⟨h.2.2.2, by omega, by omega⟩

end Proofs.BeeKEM.Variants.C1.Range.Program
