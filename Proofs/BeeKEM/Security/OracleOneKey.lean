module

public import Proofs.BeeKEM.Security.OracleSingleFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Oracle.OneKey

open MeasureTheory
open scoped ENNReal

variable {P : Suite} {W : Type} {r : Nat}

structure Program (P : Suite) (W : Type) where
  width : Nat
  budget : Nat
  finish : Nat → Batch.Tape P W width → P.PK → P.PK → P.DK → Bool

abbrev Sample (P : Suite) (W : Type) (r : Nat) :=
  Batch.Tape P W r × (Batch.Pair P × Batch.Pair P) × P.DK

def Program.play (A : Program P W) (j : Nat) (b : Bool) (x : Sample P W A.width) : Bool :=
  if j < A.budget then
    A.finish j x.1 x.2.1.1.1 x.2.1.2.1
      (if b then P.share x.2.1.2.1 x.2.1.1.2 else x.2.2)
  else false

def refresh (i : Fin r) (x : Sample P W r) : Batch.Tape P W r :=
  let t := x.1
  (t.1, (x.2.1.1, Function.update t.2.1.2 i x.2.1.2),
    Function.update t.2.2.1 i x.2.2, t.2.2.2)

def Valid (K : Keys P) (t : Batch.Tape P W r) : Prop :=
  K.sk t.2.1.1.1 = t.2.1.1.2 ∧ ∀ u, K.sk (t.2.1.2 u).1 = (t.2.1.2 u).2

variable (C : Batch.HKR P W)

def stage (cut : Nat) (t : Batch.Tape P W C.count) : Bool :=
  C.finish t.1 (Batch.view t) t.2.2.2 (fun j ↦
    if cut ≤ j.val then P.share (t.2.1.2 j).1 t.2.1.1.2 else t.2.2.1 j)

theorem stage_zero (t : Batch.Tape P W C.count) : stage C 0 t = C.run true t := by
  simp [stage, Batch.HKR.run, Batch.view, Batch.derived]

theorem stage_last {cut : Nat} (le : C.count ≤ cut) (t : Batch.Tape P W C.count) :
    stage C cut t = C.run false t := by
  have done : ∀ i : Fin C.count, ¬cut ≤ i.val := fun i ↦ not_le.mpr (i.isLt.trans_le le)
  simp [stage, Batch.HKR.run, Batch.derived, done]

def replace (i : Fin C.count) (t : Batch.Tape P W C.count) (a b : P.PK) (d : P.DK) : Bool :=
  C.finish t.1 ⟨a, fun j ↦ if j = i then b else (t.2.1.2 j).1⟩ t.2.2.2
    (fun j ↦ if j = i then d else
      if i.val ≤ j.val then P.share a (t.2.1.2 j).2 else t.2.2.1 j)

def compile (q : Nat) : Program P W where
  width := C.count
  budget := q
  finish j t a b d := if h : j < C.count then replace C ⟨j,h⟩ t a b d else false

theorem reject {q j : Nat} (past : C.count ≤ j) (b : Bool) (x : Sample P W C.count) :
    (compile C q).play j b x = false := by
  simp [Program.play, compile, not_lt.mpr past]

theorem simulate {q : Nat} (i : Fin C.count) (live : i.val < q) (b : Bool)
    (x : Sample P W C.count) {K : Keys P} (ok : Valid K (refresh i x)) :
    (compile C q).play i.val b x = stage C (if b then i.val else i.val+1) (refresh i x) := by
  let t := refresh i x
  have pk : (⟨x.2.1.1.1, fun j ↦ if j = i then x.2.1.2.1 else (x.1.2.1.2 j).1⟩ :
      Batch.Public P C.count) = Batch.view t := by
    simp only [t, refresh, Batch.view, Batch.Public.mk.injEq, true_and]
    funext j
    by_cases eq : j = i <;> simp [eq]
  simp only [Program.play, compile, live, ↓reduceIte, i.isLt, Fin.eta, replace, stage, pk]
  refine congrArg (C.finish t.1 (Batch.view t) t.2.2.2) ?_
  funext j
  by_cases eq : j = i
  · subst j
    cases b <;> simp [refresh]
  have symm := K.symmetry t.2.1.1.1 (t.2.1.2 j).1
  rw [ok.1, ok.2 j] at symm
  have cut : (if b then i.val else i.val+1) ≤ j.val ↔ i.val ≤ j.val := by
    have ne := Fin.val_ne_of_ne eq
    cases b <;> simp
    omega
  simp only [t, refresh, Function.update_of_ne eq] at symm
  simp only [refresh, cut, Function.update_of_ne eq, ite_eq_right eq, symm]

end Proofs.BeeKEM.Security.Oracle.OneKey
