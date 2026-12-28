module

public import Proofs.BeeKEM.Security.CommonPackSyntaxStep
public import Proofs.BeeKEM.Security.QueryBudget

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Syntax

variable {U R : Type}

inductive Branch (U : Type) where
  | stop (guess : Bool)
  | ask (req : Request U) (arity : Nat) (children : Fin arity → Branch U)

structure Form (U : Type) where
  size : Nat
  start : Fin size → Branch U

def Branch.Allows : Branch U → Strategy U R → Prop
  | .stop b, .stop c => b = c
  | .ask r _ bs, .ask r' go => r = r' ∧ ∀ y, ∃ i, (bs i).Allows (go y)
  | _, _ => False

def Form.Allows (F : Form U) (A : Game.Player U R) : Prop :=
  ∀ y, ∃ i, (F.start i).Allows (A y)

def Branch.limit : Branch U → Nat
  | .stop _ => 0
  | .ask _ _ bs => Finset.univ.sup (fun i ↦ (bs i).limit) + 1

def Form.limit (F : Form U) := Finset.univ.sup fun i ↦ (F.start i).limit

theorem Branch.Allows.bound {b : Branch U} {a : Strategy U R} (h : b.Allows a) :
    a.Within b.limit := by
  induction b generalizing a with
  | stop =>
    cases a with
    | stop => trivial
    | ask => contradiction
  | ask r _ bs ih =>
    cases a with
    | stop => contradiction
    | ask r' go =>
      rw [limit,Strategy.Within]
      intro y
      obtain ⟨i,ok⟩ := h.2 y
      exact (ih i ok).mono (Finset.le_sup (f := fun i ↦ (bs i).limit) (Finset.mem_univ i))

theorem Form.Allows.bound {F : Form U} {A : Game.Player U R} (h : F.Allows A) :
    Game.QueryBound A F.limit := by
  intro y
  obtain ⟨i,ok⟩ := h y
  exact ok.bound.mono (Finset.le_sup (f := fun i ↦ (F.start i).limit) (Finset.mem_univ i))

variable [DecidableEq U]

def Branch.records (s : State U) : Branch U → List (Transcript U)
  | .stop b => [⟨dag s,[],b,false⟩]
  | .ask r n bs =>
    let a := step s r
    (List.finRange n).flatMap fun i ↦
      ((bs i).records a.state).map fun t ↦ t.record r a

def Form.records (F : Form U) :=
  (List.finRange F.size).flatMap fun i ↦ (F.start i).records none

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Syntax
