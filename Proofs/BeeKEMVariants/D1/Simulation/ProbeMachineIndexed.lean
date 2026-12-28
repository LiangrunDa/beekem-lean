module

public import Proofs.BeeKEMVariants.D1.Simulation.ProbeMachineRegisters

@[expose] public section

namespace BeeKEMVariants.Dynamic.Probe

variable {d k s q c : ℕ} {A V X : Type}

variable {Y P R : Type}

namespace Instruction

def map (f : X → Y) : Instruction A V X → Instruction A V Y
  | .stop b => .stop b
  | .next x => .next (f x)
  | .read a r => .read a (f ∘ r)
  | .write a v x => .write a v (f x)

end Instruction

variable [DecidableEq A]

section Rename

variable {p : X → Instruction A V X} {u : Y → Instruction A V Y}
    {m n : A → V} {o : Result A V} {xs : List X} {edits : List (List A)}
    {e : Instruction A V X}

theorem Run.rename (h : Run p e m o) (f : X → Y)
    (same : ∀ x, u (f x) = (p x).map f) : Run u (e.map f) m o := by
  induction h with
  | stop => exact .stop _ _
  | next _ ih => exact .next (by rw [same]; exact ih)
  | read _ ih => exact .read (by rw [Function.comp_apply,same]; exact ih)
  | write _ ih => exact .write (by rw [same]; exact ih)

theorem Updates.rename (h : Updates p xs m n edits) (f : X → Y)
    (same : ∀ x, u (f x) = (p x).map f) : Updates u (xs.map f) m n edits := by
  induction h with
  | nil => exact .nil _
  | cons first _ rest => exact .cons (by rw [same]; exact first.rename f same) rest

end Rename

structure Indexed (d k : ℕ) (A V X P : Type) where
  base : A → V
  code : P → X → Instruction A V X
  select : Bits d → P
  load : Bits d → List X
  query : P → Row d k → Bits k → X

namespace Indexed
variable (m : Indexed d k A V X P)

def runAs (j : P) (x : X) : P × X := (j,x)

def fixed : Cached d k A V (P × X) P where
  base := m.base
  code t := (m.code t.1 t.2).map (runAs t.1)
  load y := (m.load y).map (runAs (m.select y))
  query f b j := runAs j (m.query j f b)

def Uses (s q : ℕ) (goal : Test d k) : Prop :=
  ∀ y : Bits d,
    let j := m.select y
    ∃ (mem : A → V) (edits : List (List A)),
      Updates (m.code j) (m.load y) m.base mem edits ∧ (Updates.touched edits).card ≤ s ∧
      ∀ f b, ∃ o, Run (m.code j) (m.code j (m.query j f b)) mem o ∧
        (o.answer = true ↔ goal y f b) ∧ (o.answer = true → o.reads.length ≤ q)

variable {m} {goal : Test d k}

theorem Uses.fixed (h : m.Uses s q goal) : m.fixed.Uses s q goal := by
  intro y
  obtain ⟨mem,edits,path,limit,test⟩ := h y
  let j := m.select y
  have same (x : X) : m.fixed.code (runAs j x) = (m.code j x).map (runAs j) := rfl
  refine ⟨mem,j,edits,path.rename (runAs j) same,limit,?_⟩
  intro f b
  obtain ⟨o,run,ok,cost⟩ := test f b
  exact ⟨o,run.rename (runAs j) same,ok,cost⟩

noncomputable def Uses.layout [Fintype R] (h : m.Uses s q goal) (encode : P ↪ (R → V))
    (truth : ∀ y f b, goal y f b ↔ matchesAt y f b) :
    Layout d k (s + Fintype.card R) (q + Fintype.card R) (A ⊕ R) V :=
  h.fixed.layout encode truth

end Indexed

end BeeKEMVariants.Dynamic.Probe
