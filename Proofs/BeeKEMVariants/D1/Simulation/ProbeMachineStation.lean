module

public import Proofs.BeeKEMVariants.D1.Simulation.ProbeMachineStream
public import Proofs.BeeKEMVariants.D1.History.LocalSharedStream

@[expose] public section

namespace BeeKEMVariants.Dynamic.Probe

variable {d k s q c : ℕ} {A V X : Type}

namespace Station

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open D1LocalShared

abbrev User (d k : ℕ) := Fin (1 + 2*d + 2*columns d k)

structure Device (d k : ℕ) (A V X : Type) where
  base : A → V
  code : X → Instruction A V X
  put : Request (User d k) → X
  get : Request (User d k) → X

variable (p : Device d k A V X)

noncomputable def machine : Machine d k A V X where
  base := p.base
  code := p.code
  load y := List.ofFn fun i ↦ p.put (stepOf d k i (y i))
  query f b := p.get (lookup d k f b)

theorem steps (y : Bits d) : ((machine p).load y).length = d := List.length_ofFn

def permitted (d k : ℕ) (y : Bits d) (f : Row d k) (b : Bits k) :=
  Ledger.plan (state d k y) (lookup d k f b) ≠ .deny

theorem permitted_iff (y : Bits d) (f : Row d k) (b : Bits k) :
    permitted d k y f b ↔ matchesAt y f b := by
  rw [permitted,decisions]
  split
  · exact iff_of_true (by nofun) (by assumption)
  exact iff_of_false (fun h ↦ h rfl) (by assumption)

variable [DecidableEq A]

structure Implements (rep : Ledger.State (User d k) → (A → V) → Prop) (c q : ℕ) : Prop where
  initial : rep (D1LocalReady.execute (population d k) (build d k)) p.base
  update : ∀ (y : Bits d) (i : Fin d) mem, rep (stageAt d k y i.val) mem →
    let t := stageAt d k y i.val
    let r := stepOf d k i (y i)
    Ledger.plan t r = .receive (recipient d k) ((agenda d k).old (label i (y i))) →
      ∃ o, Run p.code (p.code (p.put r)) mem o ∧ o.writes.toFinset.card ≤ c ∧
        rep (Ledger.step t r) o.memory
  terminal : ∀ (y : Bits d) (f : Row d k) (b : Bits k) mem, rep (state d k y) mem →
    ∃ o, Run p.code (p.code (p.get (lookup d k f b))) mem o ∧
      (o.answer = true ↔ Ledger.plan (state d k y) (lookup d k f b) ≠ .deny) ∧
      (o.answer = true → o.reads.length ≤ q)

variable {p} {rep : Ledger.State (User d k) → (A → V) → Prop}

theorem Implements.ready (h : Implements p rep c q) (y : Bits d) :
    ∃ mem edits, Updates p.code ((machine p).load y) p.base mem edits ∧
      (∀ w ∈ edits, w.toFinset.card ≤ c) ∧ rep (state d k y) mem := by
  let stream := fun i : Fin d ↦ p.put (stepOf d k i (y i))
  let valid := fun n ↦ rep (stageAt d k y n)
  have start : valid 0 p.base := by
    rw [show valid 0 = rep (stageAt d k y 0) from rfl,stage_zero]
    exact h.initial
  have next (i : Fin d) (mem) (ok : valid i.val mem) :
      ∃ o, Run p.code (p.code (stream i)) mem o ∧ o.writes.toFinset.card ≤ c ∧
        valid (i.val+1) o.memory := by
    obtain ⟨yes,after⟩ := stage_step d k y i
    obtain ⟨o,run,small,new⟩ := h.update y i mem ok yes
    refine ⟨o,run,small,?_⟩
    change rep (stageAt d k y (i.val+1)) o.memory
    rw [after]
    exact new
  rw [← stage_end]
  exact Updates.loaded stream valid start next

theorem Implements.bound (h : Implements p rep c q) :
    (machine p).PerStep c q (permitted d k) := by
  intro y
  obtain ⟨mem,edits,steps,cap,ok⟩ := h.ready y
  exact ⟨mem,edits,steps,cap,fun f b ↦ h.terminal y f b mem ok⟩

noncomputable def Implements.layout (h : Implements p rep c q) :
    Layout d k (d*c) q A V :=
  h.bound.layout (fun y ↦ (steps p y).le) permitted_iff

noncomputable def ofTotal {m : Machine d k A V X} (h : m.Uses s q (query d k)) :
    Layout d k s q A V :=
  h.layout (query_iff d k)

noncomputable def ofEach (h : (machine p).PerStep c q (query d k)) :
    Layout d k (d*c) q A V :=
  h.layout (fun y ↦ (steps p y).le) (query_iff d k)

end Station

end BeeKEMVariants.Dynamic.Probe
