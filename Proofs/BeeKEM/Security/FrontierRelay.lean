module

public import Proofs.BeeKEM.Security.FrontierTraffic

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Frontier.Relay

open Finset

variable {U : Type} [DecidableEq U] {P : Suite}

def Latest (v : BeeKEM.Sample U P) (s : View) (x : U) (j : Nat) :=
  j ∈ s ∧ (∃ τ, v.ops j = .update x τ) ∧
    ∀ l ∈ s, ∀ τ, v.ops l = .update x τ → l ≤ j

def Recorded (v : BeeKEM.Sample U P) (s : View) (b : U) (R : View) :=
  ∀ x, x ≠ b → ∀ j, Latest v s x j → j ∈ R

def Published (v : BeeKEM.Sample U P) (R : View) :=
  ∀ e ∈ v.seen, Recorded v (v.net.dag.atEvent e) (v.ops e).author R

def Ready (g : Group U P) (R : View) :=
  (∀ x, Recorded g.whole (g.inbox x) x R) ∧ Published g.whole R

variable {s t R R' : View} {v : BeeKEM.Sample U P} {x b : U} {j l : Nat}

theorem Latest.restrict (last : Latest v s x j) (sub : t ⊆ s) (mem : j ∈ t) :
    Latest v t x j :=
  ⟨mem,last.2.1,fun e he ↦ last.2.2 e (sub he)⟩

theorem Latest.unique (one : Latest v s x j) (two : Latest v s x l) : j = l := by
  obtain ⟨a,ha⟩ := one.2.1
  obtain ⟨c,hc⟩ := two.2.1
  exact le_antisymm (two.2.2 _ one.1 _ ha) (one.2.2 _ two.1 _ hc)

theorem Recorded.mono (ok : Recorded v s b R) (sub : R ⊆ R') :
    Recorded v s b R' :=
  fun _ ne _ last ↦ sub (ok _ ne _ last)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Frontier.Relay
