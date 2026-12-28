module

public import Proofs.BeeKEM.Security.LiveAdaptiveEdit

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

open Growing.RepeatedRecovery.Broadcast.Adaptive (Changes)
variable {U : Type}

inductive Weakens : Query U → Query U → Prop where
  | same (q : Query U) : Weakens q q
  | hide (u : U) (c op : Nat) : Weakens (.challenge u c op) (.reveal u c)

theorem changes {qs ys : List (Query U)} (log : List.Forall₂ Weakens qs ys) :
    Changes (fun _ ↦ false) qs ys := by
  refine ⟨log.imp ?_⟩
  intro q y step
  cases step with
  | same => exact .same _
  | hide => exact .opened _ _ _ rfl

theorem weaken {g : DAG} {k : Nat} {qs ys : List (Query U)}
    (log : List.Forall₂ Weakens qs ys) (ok : BeePred g k qs) : BeePred g k ys :=
  (changes log).safe ok

end Proofs.BeeKEM.Security.Live.Phase
