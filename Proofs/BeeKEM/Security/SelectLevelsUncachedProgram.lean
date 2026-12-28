module

public import Proofs.BeeKEM.Security.SelectLevelsSummitAll

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Uncached

open MeasureTheory IdealSecret SingleChallenge
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} {d j k u v : Nat}

open FirstKey (names offered)

def missing {X : Type} [DecidableEq X] (l xs : List X) :=
  xs.filter (fun x ↦ decide (x ∉ l))

theorem mem_missing {X : Type} [DecidableEq X] {x : X} {l xs : List X} :
    x ∈ missing l xs ↔ x ∈ xs ∧ x ∉ l := by
  simp [missing]

variable (fill : P.SK) (c k b : Nat)

def respond (l history : List P.PK) : Request U → Response U P n → Response U P n
  | .compromise _, .inl (.snapshot s) =>
    let now := s.held.take k
    let selected := FirstKey.known b (history ++ missing l (now.map Prod.fst))
    .inl (.snapshot {s with held := now.map (FirstKey.expose fill (l.toFinset ∪ selected))})
  | _, y => y

def adapt (l history : List P.PK) :
    Strategy U (Response U P n) → Strategy U (Response U P n)
  | .stop u => .stop u
  | .ask r next => .ask r fun y ↦
    adapt (Collect.advance c l r y) (history ++ missing l (names k r y))
      (next (respond fill k b l history r y))

def player (A : Veil.Player U P n) : Veil.Player U P n :=
  fun y ↦ adapt fill c k b [] [] (A y)

theorem limited {a : Strategy U (Response U P n)} (lim : a.Within q)
    (l history : List P.PK) : (adapt fill c k b l history a).Within q := by
  induction a generalizing q l history with
  | stop => trivial
  | ask r next ih =>
    cases q with
    | zero => contradiction
    | succ q =>
      rw [adapt]
      exact fun _ ↦ ih _ (lim _) _ _

theorem query {A : Veil.Player U P n} (lim : Game.QueryBound A q) :
    Game.QueryBound (player fill c k b A) q := fun y ↦ limited fill c k b (lim y) _ _

theorem fixed {i : Target.Choice m q} {v : Target.ViewState (User m)}
    {a : Strategy (User m) (Response (User m) P n)} (ok : Target.Fixed i j v a)
    (l history : List P.PK) : Target.Fixed i j v (adapt fill c k b l history a) := by
  induction a generalizing j v l history with
  | stop => trivial
  | ask r next ih =>
    rw [Target.Fixed] at ok
    rw [adapt,Target.Fixed]
    exact ⟨ok.1,fun _ ↦ ih _ (ok.2 _) _ _⟩

theorem before {i : Target.Choice m q} {A : Veil.Player (User m) P n} (ok : Target.Before i A) :
    Target.Before i (player fill c k b A) := fun y ↦ fixed fill c k b (ok y) _ _

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Uncached
