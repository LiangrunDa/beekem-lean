module

public import Proofs.BeeKEMVariants.D1.Vault.Cell

@[expose] public section

namespace BeeKEMVariants.Dynamic.Vault
open Replay Controller

variable {B : ℕ} {P S W A : Type}

/-- The program that reads snapshots and session keys cannot inspect
the experimental storage directly. Every continuation is adaptive. -/
inductive Script (B : ℕ) (S W A : Type) where
  | done (a : A)
  | expose (i : Fin B) (more : Option S → Script B S W A)
  | ask (i : Fin B) (r : Bool) (more : Option W → Script B S W A)

structure State (B : ℕ) (W A : Type) where
  app : A
  cells : Store B W

abbrev Outcome (B : ℕ) (W A : Type) := Result B (State B W A)

def Script.execute (v : Store B W) : Script B S W A → Probe B (Option S) (State B W A)
  | .done a => .done ⟨a,v⟩
  | .expose i more => .expose i fun y ↦ execute v (more y)
  | .ask i r more =>
    let z := take v i r
    execute z.2 (more z.1)

def Along (q : Fin B) (s : Bool) (x y : Outcome B W A) : Prop :=
  x.value.app = y.value.app ∧ x.exposed = y.exposed ∧ Coupled q s x.value.cells y.value.cells

def Block (q : Fin B) (s : Bool) (x y : Outcome B W A) : Prop :=
  used x.value.cells q s ∧ used y.value.cells q s

variable {v u : Store B W} {q : Fin B} {s : Bool}

theorem Script.lock (w : Script B S W A) (sk : Fin B → Option S)
    (h : used v q s) :
    used (((w.execute v).run sk).value.cells) q s := by
  induction w generalizing v with
  | done => exact h
  | expose i _ ih => exact ih (sk i) h
  | ask i r _ ih => exact ih (take v i r).1 (h.take i r)

theorem Script.agree (w : Script B S W A) (sk : Fin B → Option S)
    (p : Coupled q s v u) :
    let x := (w.execute v).run sk
    let y := (w.execute u).run sk
    Along q s x y ∨ Block q s x y := by
  induction w generalizing v u with
  | done => exact .inl ⟨rfl,rfl,p⟩
  | expose i _ ih =>
    rcases ih (sk i) p with ok | bad
    · exact .inl ⟨ok.1,congrArg (insert i) ok.2.1,ok.2.2⟩
    exact .inr bad
  | ask i r more ih =>
    simp only [execute]
    rcases p.take i r with ⟨a,b⟩ | ⟨eq,h⟩
    · exact .inr ⟨(more _).lock sk a,(more _).lock sk b⟩
    rw [eq]
    exact ih _ h

end BeeKEMVariants.Dynamic.Vault
