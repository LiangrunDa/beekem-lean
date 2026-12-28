module

public import Proofs.BeeKEMVariants.D1.Probe.Model

@[expose] public section

namespace BeeKEMVariants.Dynamic.Probe

variable {d k s q c : ℕ} {A V X : Type}

inductive Instruction (A V X : Type) where
  | stop (answer : Bool)
  | next (state : X)
  | read (address : A) (resume : V → X)
  | write (address : A) (value : V) (state : X)

structure Result (A V : Type) where
  memory : A → V
  answer : Bool
  reads : List A
  writes : List A
  initial : Finset A

variable [DecidableEq A]

namespace Result

def fetch (o : Result A V) (a : A) : Result A V :=
  {o with reads := a :: o.reads, initial := insert a o.initial}

def put (o : Result A V) (a : A) : Result A V :=
  {o with writes := a :: o.writes, initial := o.initial.erase a}

end Result

inductive Run (p : X → Instruction A V X) :
    Instruction A V X → (A → V) → Result A V → Prop where
  | stop (b : Bool) (m : A → V) : Run p (.stop b) m ⟨m,b,[],[],∅⟩
  | next {x m o} (tail : Run p (p x) m o) : Run p (.next x) m o
  | read {a : A} {r : V → X} {m : A → V} {o}
      (tail : Run p (p (r (m a))) m o) : Run p (.read a r) m (o.fetch a)
  | write {a v x m o} (tail : Run p (p x) (Function.update m a v) o) :
      Run p (.write a v x) m (o.put a)

namespace Run

variable {p : X → Instruction A V X} {e : Instruction A V X}
    {m n : A → V} {o t : Result A V}

theorem old (h : Run p e m o) (a : A) (fresh : a ∉ o.writes) : o.memory a = m a := by
  induction h with
  | stop => rfl
  | next _ ih => exact ih fresh
  | read _ ih => exact ih fresh
  | write tail ih =>
    simp only [Result.put,List.mem_cons,not_or] at fresh
    exact (ih fresh.2).trans (Function.update_of_ne fresh.1 _ _)

theorem short (h : Run p e m o) : o.initial.card ≤ o.reads.length := by
  induction h with
  | stop => simp
  | next _ ih => exact ih
  | read _ ih => exact (Finset.card_insert_le ..).trans (Nat.succ_le_succ ih)
  | write _ ih => exact (Finset.card_erase_le ..).trans ih

theorem replay (h : Run p e m o) (g : Run p e n t)
    (same : ∀ a ∈ o.initial, m a = n a) :
    o.answer = t.answer ∧ o.reads = t.reads ∧ o.writes = t.writes ∧ o.initial = t.initial := by
  induction h generalizing n t with
  | stop => cases g; exact ⟨rfl,rfl,rfl,rfl⟩
  | next _ ih => cases g with | next next => exact ih next same
  | @read a r m o tail ih =>
    cases g with
    | @read _ _ _ t next =>
      have value := same a (Finset.mem_insert_self ..)
      rw [← value] at next
      obtain ⟨ans,rs,ws,src⟩ := ih next fun i hi ↦ same i (Finset.mem_insert_of_mem hi)
      exact ⟨ans,congrArg (a :: ·) rs,ws,congrArg (insert a) src⟩
  | @write a v x m o tail ih =>
    cases g with
    | @write _ _ _ _ t next =>
      have agree (i : A) (hi : i ∈ o.initial) :
          Function.update m a v i = Function.update n a v i := by
        by_cases h : i = a
        · simp [h]
        rw [Function.update_of_ne h,Function.update_of_ne h]
        exact same i (Finset.mem_erase.mpr ⟨h,hi⟩)
      obtain ⟨ans,rs,ws,src⟩ := ih next agree
      exact ⟨ans,rs,congrArg (a :: ·) ws,congrArg (fun u ↦ Finset.erase u a) src⟩

end Run

end BeeKEMVariants.Dynamic.Probe
