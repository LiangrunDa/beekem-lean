module

public import Proofs.BeeKEMVariants.D1.Simulation.ProbeMachinePrefix
public import Proofs.BeeKEMVariants.D1.History.LocalShared

@[expose] public section

namespace BeeKEMVariants.Dynamic.Probe

variable {d k s q c : ℕ} {A V X : Type}

namespace Station
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open D1LocalShared D1LocalReady

def Legal (d k : ℕ) (s : Ledger.State (User d k)) :=
  Small s.hist ∧ ∃ qs, Accepted (Ledger.init (population d k).root) qs ∧
    execute (population d k) qs = s

theorem legal_stage (y : Bits d) (k n : ℕ) : Legal d k (stageAt d k y n) :=
  ⟨late_small _ _ _ _ (segment_nodup y n),_,
    late_ok (agenda d k) (table d k) (reader d k) _ (segment_nodup y n),rfl⟩

theorem legal_end (y : Bits d) (k : ℕ) : Legal d k (state d k y) :=
  ⟨late_small _ _ _ _ (choice_distinct y),_,(process d k y).2.1,rfl⟩

theorem feed_exact (p : Device d k A V X) (y : Bits d) :
    (machine p).load y = (privateSteps d k y).map p.put := by
  simp only [machine,List.ofFn_eq_map,privateSteps,fetch,choicesOf,List.map_map]
  rfl

variable [DecidableEq A] (p : Device d k A V X)

structure Local (rep : Ledger.State (User d k) → (A → V) → Prop) (c q : ℕ) : Prop where
  initial : rep (execute (population d k) (build d k)) p.base
  update : ∀ s mem, Legal d k s → rep s mem → ∀ x t i,
    let r := Request.deliver x t (recipient d k)
    Ledger.plan s r = .receive (recipient d k) i →
      ∃ o, Run p.code (p.code (p.put r)) mem o ∧ o.writes.toFinset.card ≤ c ∧
        rep (Ledger.step s r) o.memory
  test : ∀ s mem, Legal d k s → rep s mem → ∀ x t,
    let r := Request.deliver x t (recipient d k)
    ∃ o, Run p.code (p.code (p.get r)) mem o ∧
      (o.answer = true ↔ Ledger.plan s r ≠ .deny) ∧ (o.answer = true → o.reads.length ≤ q)

variable {p} {rep : Ledger.State (User d k) → (A → V) → Prop}

theorem Local.specialize (h : Local p rep c q) : Implements p rep c q where
  initial := h.initial
  update := by
    intro y i mem ok
    exact h.update _ mem (legal_stage y k i.val) ok
      ((agenda d k).addr (label i (y i))).1 ((agenda d k).addr (label i (y i))).2
      ((agenda d k).old (label i (y i)))
  terminal := by
    intro y f b mem ok
    exact h.test _ mem (legal_end y k) ok
      ((population d k).a (code f b)) ((agenda d k).num (code f b))

noncomputable def Local.layout (h : Local p rep c q) : Layout d k (d*c) q A V :=
  h.specialize.layout

end Station

end BeeKEMVariants.Dynamic.Probe
