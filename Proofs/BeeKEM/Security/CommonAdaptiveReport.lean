module

public import Proofs.BeeKEM.Security.CommonAdaptiveChain
public import Proofs.BeeKEM.Security.CommonCostAdaptiveRepair

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {X : Type} {P : Suite} {n m q h k L M : Nat}

open Meter.Sheet (Compatible repairMask)

instance fieldCountable : Countable (Field m q) := by
  let code : Field m q → (User m ⊕ User m) ⊕ (Slot q ⊕ Slot q)
    | .registered u => .inl (.inl u)
    | .localKey u => .inl (.inr u)
    | .dummy i => .inr (.inl i)
    | .epoch i => .inr (.inr i)
  apply Function.Injective.countable (f := code)
  intro a b eq
  cases a <;> cases b <;> simp_all [code]

namespace Decision

def remember : Decision P m q h X → Decision P m q h (X × List (Field m q))
  | .done i => .done (i,[])
  | .ask a next => .ask a fun v ↦
    (remember (next v)).chain fun y ↦ .done (y.1, a :: y.2)

theorem remember_eval (T : Decision P m q h X) (s : Inputs P m q h) :
    T.remember.eval s = (T.eval s, (T.eval s).2) := by
  induction T with
  | done => rfl
  | ask a next ih =>
    simp only [remember, eval, eval_chain, value, ih, List.append_nil]

end Decision

namespace Prefix

open Decision

abbrev Report (X : Type) (m q : Nat) := Option X × List (Field m q)

def adjust (log : List (Field m q)) (C : Menu m q L) : Menu m q L :=
  ⟨fun r ↦ repairMask log (C.mask r), C.fallback⟩

variable (C : X → Menu m q L) (use : Access m) (k : Nat)

def plan : Report X m q → Design m q k L 1
  | (none,_) => blank m q k L 1
  | (some i,log) => (adjust log (C i)).design k use

theorem sound (y : Report X m q) : Sound (plan C use k y) (fun a c ↦ use a c = true) := by
  rcases y with ⟨_ | i,log⟩
  · exact blank_sound _
  · exact (adjust log (C i)).sound _ _

theorem approved (T : Decision P m q h (Option X)) (s : Inputs P m q h)
    (i : X) (r : Fin L) (u : Transcript (User m))
    (selected : T.value s = some i) (access : permitted ((C i).mask r) T s)
    (good : ValidMask use k u ((C i).mask r)) :
    Decision.check (plan C use k) (T.remember.eval s) = true ∧
      (plan C use k (T.remember.value s)).ok u = true := by
  let log := (T.eval s).2
  have valid : Compatible log ((C i).mask r) := access
  rw [value, remember_eval, show T.eval s = (some i,log) from Prod.ext selected rfl]
  refine ⟨(Decision.check_iff ..).mpr ?_, ((adjust log (C i)).chosen_iff k use u).mpr ⟨r,?_⟩⟩
  · intro a mem j
    exact valid.repaired ((C i).mask j) a mem
  · change ValidMask use k u (repairMask log ((C i).mask r))
    rw [valid.unchanged]
    exact good

end Prefix

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive
