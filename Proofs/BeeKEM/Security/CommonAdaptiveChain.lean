module

public import Proofs.BeeKEM.Security.CommonAdaptiveDecision

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {X : Type} {P : Suite} {n m q h k L M : Nat}

namespace Decision

variable {Y Z : Type}

def chain (T : Decision P m q h X) (f : X → Decision P m q h Y) :
    Decision P m q h Y :=
  match T with
  | .done i => f i
  | .ask a next => .ask a fun v ↦ (next v).chain f

def value (T : Decision P m q h X) (w : Inputs P m q h) : X := (T.eval w).1

def permitted (N : Mask m q) (T : Decision P m q h X) (w : Inputs P m q h) : Prop :=
  ∀ a ∈ (T.eval w).2, a.allowed N = true

theorem eval_chain (T : Decision P m q h X) (f : X → Decision P m q h Y)
    (w : Inputs P m q h) :
    (T.chain f).eval w =
      ((f (T.value w)).value w, (T.eval w).2 ++ ((f (T.value w)).eval w).2) := by
  induction T with
  | done => rfl
  | ask a next ih =>
    simp only [chain, eval, value, ih, List.cons_append]

theorem value_chain (T : Decision P m q h X) (f : X → Decision P m q h Y)
    (w : Inputs P m q h) : (T.chain f).value w = (f (T.value w)).value w := by
  rw [value, eval_chain]

theorem permitted_chain (N : Mask m q) (T : Decision P m q h X)
    (f : X → Decision P m q h Y) (w : Inputs P m q h) :
    permitted N (T.chain f) w ↔ permitted N T w ∧ permitted N (f (T.value w)) w := by
  simp only [permitted, eval_chain, List.mem_append, or_imp, forall_and]

theorem permitted_check (J : X → Design m q k L M)
    (T : Decision P m q h X) (w : Inputs P m q h) :
    check J (T.eval w) = true ↔ ∀ r, permitted ((J (T.value w)).mask r) T w := by
  rw [check_iff]
  exact ⟨fun ok r a ha ↦ ok a ha r, fun ok a ha r ↦ ok r a ha⟩

def gather : {n : Nat} → (Fin n → Decision P m q h X) → Decision P m q h (Fin n → X)
  | 0, _ => .done Fin.elim0
  | _+1, t => (t 0).chain fun a ↦ (gather (fun i ↦ t i.succ)).chain fun v ↦
    .done (Fin.cons a v)

theorem value_gather (w : Inputs P m q h) (t : Fin n → Decision P m q h X) :
    (gather t).value w = fun i ↦ (t i).value w := by
  induction n with
  | zero => exact funext fun i ↦ Fin.elim0 i
  | succ n ih =>
    rw [gather, value_chain, value_chain, ih]
    funext i
    cases i using Fin.cases <;> rfl

theorem permitted_gather (N : Mask m q) (w : Inputs P m q h)
    (t : Fin n → Decision P m q h X) :
    permitted N (gather t) w ↔ ∀ i, permitted N (t i) w := by
  induction n with
  | zero => simp [gather, permitted, eval]
  | succ n ih =>
    rw [gather, permitted_chain, permitted_chain, ih, Fin.forall_fin_succ]
    simp only [permitted, eval, List.not_mem_nil, false_implies, implies_true, and_true]

end Decision

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive
