module

public import Proofs.BeeKEMVariants.D1.Simulation.ProbeMachineUpdates

@[expose] public section

namespace BeeKEMVariants.Dynamic.Probe

variable {d k s q c : ℕ} {A V X : Type}

structure Machine (d k : ℕ) (A V X : Type) where
  base : A → V
  code : X → Instruction A V X
  load : Bits d → List X
  query : Row d k → Bits k → X

abbrev Test (d k : ℕ) := Bits d → Row d k → Bits k → Prop

def matchesAt (y : Bits d) (f : Row d k) (b : Bits k) := ∀ i : Fin k, y (f i) = b i
def labels (y : Bits d) (f : Row d k) : Bits k := fun i ↦ y (f i)

theorem positive (y : Bits d) (f : Row d k) : matchesAt y f (labels y f) := fun _ ↦ rfl

namespace Machine

variable [DecidableEq A] (m : Machine d k A V X)

def Executes (writes : List (List A) → Prop) (reads : Result A V → Prop) (goal : Test d k) : Prop :=
  ∀ y : Bits d, ∃ (mem : A → V) (edits : List (List A)),
    Updates m.code (m.load y) m.base mem edits ∧ writes edits ∧
      ∀ f b, ∃ o, Run m.code (m.code (m.query f b)) mem o ∧
        (o.answer = true ↔ goal y f b) ∧ (o.answer = true → reads o)

def Uses (s q : ℕ) (goal : Test d k) : Prop :=
  m.Executes (fun changes ↦ (Updates.touched changes).card ≤ s)
    (fun o ↦ o.reads.length ≤ q) goal

def PerStep (c q : ℕ) (goal : Test d k) : Prop :=
  m.Executes (fun changes ↦ ∀ w ∈ changes, w.toFinset.card ≤ c)
    (fun o ↦ o.reads.length ≤ q) goal

def Bounded (s q : ℕ) (goal : Test d k) : Prop :=
  m.Executes (fun changes ↦ (Updates.touched changes).card ≤ s)
    (fun o ↦ o.initial.card ≤ q) goal

variable {m} {goal : Test d k} {writes : List (List A) → Prop} {reads : Result A V → Prop}

theorem Executes.account (h : m.Executes writes reads goal)
    (write_limit : ∀ y mem edits, Updates m.code (m.load y) m.base mem edits →
      writes edits → (Updates.touched edits).card ≤ s)
    (read_limit : ∀ x mem o, Run m.code (m.code x) mem o → reads o → o.initial.card ≤ q) :
    m.Bounded s q goal := by
  intro y
  obtain ⟨mem,edits,run,limit,check⟩ := h y
  refine ⟨mem,edits,run,write_limit y _ _ run limit,?_⟩
  intro f b
  obtain ⟨o,test,exactly,cost⟩ := check f b
  exact ⟨o,test,exactly,fun yes ↦ read_limit _ _ _ test (cost yes)⟩

theorem Uses.bounded (h : m.Uses s q goal) : m.Bounded s q goal :=
  Executes.account h (fun _ _ _ _ cost ↦ cost) (fun _ _ _ test cost ↦ test.short.trans cost)

theorem PerStep.bounded (h : m.PerStep c q goal) {n : ℕ}
    (size : ∀ y, (m.load y).length ≤ n) : m.Bounded (n*c) q goal :=
  Executes.account h (fun y _ _ run cap ↦ (run.per cap).trans (Nat.mul_le_mul_right _ (size y)))
    (fun _ _ _ test cost ↦ test.short.trans cost)

noncomputable def Bounded.layout (h : m.Bounded s q goal)
    (truth : ∀ y f b, goal y f b ↔ matchesAt y f b) : Layout d k s q A V := by
  classical
  unfold Bounded Executes at h
  choose mem edits update cap test using h
  choose out run correct short using test
  have yes (y : Bits d) (f : Row d k) : (out y f (labels y f)).answer = true :=
    (correct _ _ _).mpr ((truth _ _ _).mpr (positive y f))
  exact {
    base := m.base
    after := mem
    writes := fun y ↦ Updates.touched (edits y)
    small := cap
    old := fun y ↦ (update y).old
    reads := fun y f ↦ (out y f (labels y f)).initial
    short := fun y f ↦ short _ _ _ (yes y f)
    agree := by
      intro y f z same j
      have playback := (run y f (labels y f)).replay (run z f (labels y f)) same
      have accepted := (correct z f (labels y f)).mp (playback.1.symm.trans (yes y f))
      exact (((truth _ _ _).mp accepted) j).symm
  }

noncomputable def Uses.layout (h : m.Uses s q goal)
    (truth : ∀ y f b, goal y f b ↔ matchesAt y f b) : Layout d k s q A V :=
  h.bounded.layout truth

noncomputable def PerStep.layout (h : m.PerStep c q goal)
    (size : ∀ y, (m.load y).length ≤ d) (truth : ∀ y f b, goal y f b ↔ matchesAt y f b) :
    Layout d k (d*c) q A V :=
  (h.bounded size).layout truth

end Machine

end BeeKEMVariants.Dynamic.Probe
