module

public import Proofs.BeeKEM.Security.Composition

@[expose] public section

namespace Proofs.BeeKEM.Security.Oracle

open MeasureTheory
open scoped ENNReal

variable {P : Suite} {W : Type} {r : Nat}

inductive Dialogue (Q : Type) (Y : Q → Type) where
  | stop (out : Bool)
  | ask (q : Q) (next : Y q → Dialogue Q Y)

namespace Dialogue

variable {Q X : Type} {Y : Q → Type} (answer : ∀ q, Y q)

def run : Dialogue Q Y → List Q × Bool
  | .stop b => ([], b)
  | .ask q next =>
    let z := run (next (answer q))
    (q :: z.1, z.2)

def collect : (n : Nat) → (ask : Fin n → Q) → (∀ i, Y (ask i) → X) →
    ((Fin n → X) → Dialogue Q Y) → Dialogue Q Y
  | 0, _, _, next => next Fin.elim0
  | n+1, f, read, next =>
    .ask (f 0) fun x ↦ collect n (fun i ↦ f i.succ) (fun i ↦ read i.succ)
      (fun tail ↦ next (Fin.cons (read 0 x) tail))

theorem collect_run (n : Nat) (f : Fin n → Q) (read : ∀ i, Y (f i) → X)
    (next : (Fin n → X) → Dialogue Q Y) :
    run answer (collect n f read next) =
      let rest := run answer (next (fun i ↦ read i (answer (f i))))
      (List.ofFn f ++ rest.1, rest.2) := by
  induction n with
  | zero =>
    have eq : (Fin.elim0 : Fin 0 → X) = (fun i ↦ read i (answer (f i))) :=
      funext fun i ↦ Fin.elim0 i
    simp only [collect, eq, List.ofFn_zero, List.nil_append]
  | succ n ih =>
    let values := fun i ↦ read i (answer (f i))
    have eq : Fin.cons (values 0) (fun i : Fin n ↦ values i.succ) = values :=
      Fin.cons_self_tail values
    simp only [collect, run, ih, List.ofFn_succ, List.cons_append]
    dsimp only [values] at eq
    rw [eq]

end Dialogue

end Proofs.BeeKEM.Security.Oracle
