module

public import Proofs.BeeKEM.Security.PhaseJournal
public import Proofs.BeeKEM.Security.QueryBudget

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

open MeasureTheory IdealSecret SingleChallenge
open scoped ENNReal

variable {U Ω : Type} {P : Suite} {n k lo hi : Nat}

def send (lo hi j : Nat) : Request U → Request U
  | .challenge u c => if lo ≤ j ∧ j < hi then .challenge u c else .reveal u c
  | r => r

def respond (p : Fin lo → Bits n) (j : Nat) (r : Request U) (a : Answer U P n) :
    Answer U P n :=
  match r, a with
  | .challenge .., .inr (some z) =>
    if h : j < lo then .inr (some (p ⟨j,h⟩)) else .inr (some z)
  | _, _ => a

variable [DecidableEq U]

def wrap (k hi : Nat) (p : Fin lo → Bits n) :
    Seen U P → List (Query U) → Nat → Play U P n → Play U P n
  | g, qs, _, .stop b => .stop (b && (Cost.check (Public.graph (g,∅)) k qs.reverse).value)
  | g, qs, j, .ask r next =>
    .ask (send lo hi j r) fun y ↦
      wrap k hi p (advance g r y) (record g r y :: qs) (j+r.cost)
        (next (respond p j r y))

def player (k hi : Nat) (p : Fin lo → Bits n) (A : Player U P n) : Player U P n :=
  fun y ↦ wrap k hi p none [] 0 (A y)

theorem wrap_within (k hi : Nat) (p : Fin lo → Bits n) (g : Seen U P)
    (qs : List (Query U)) (j : Nat) {a : Play U P n} {q : Nat} (limit : a.Within q) :
    (wrap k hi p g qs j a).Within q := by
  induction a generalizing g qs j q with
  | stop => rw [wrap]; trivial
  | ask r next ih =>
    cases q with
    | zero => contradiction
    | succ q =>
      rw [wrap]
      exact fun _ ↦ ih _ _ _ _ (limit _)

theorem limit (k hi : Nat) (p : Fin lo → Bits n) {A : Player U P n} {q : Nat}
    (h : Game.QueryBound A q) : Game.QueryBound (player k hi p A) q :=
  fun _ ↦ wrap_within k hi p _ _ _ (h _)

theorem plain_send (I : Public.Inputs U P) (k lo hi j : Nat) (s : Public.State U P)
    (r : Request U) : I.plain k s (send lo hi j r) = I.plain k s r := by
  cases r with
  | challenge => simp only [send]; split <;> rfl
  | _ => rfl

omit [DecidableEq U] in
theorem send_weakens (lo hi j : Nat) (r : Request U) (a : Public.Frame U P) :
    Weakens (r.record a) ((send lo hi j r).record a) := by
  cases r with
  | challenge =>
    simp only [send]
    split
    · exact .same _
    · exact .hide _ _ _
  | _ => exact .same _

end Proofs.BeeKEM.Security.Live.Phase
