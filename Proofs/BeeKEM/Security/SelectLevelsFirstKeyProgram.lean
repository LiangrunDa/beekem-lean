module

public import Proofs.BeeKEM.Security.SelectLevelsFirstKeyOrder

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.FirstKey

open MeasureTheory IdealSecret SingleChallenge
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} {d j k u v : Nat}

def names (k : Nat) : Request U → Response U P n → List P.PK
  | .compromise _, .inl (.snapshot s) => (s.held.take k).map Prod.fst
  | _, _ => []

theorem take_keys (k : Nat) (r : Request U) (y : Response U P n) :
    names k r y = (offered r y).take k := by
  cases r with
  | compromise =>
    rcases y with y|_
    · cases y <;> simp [names,offered,List.map_take]
    · simp [names,offered]
  | _ => simp [names,offered]

variable (fill : P.SK) (k b : Nat)

def expose (S : Finset P.PK) (e : P.PK × P.SK) : P.PK × P.SK :=
  if e.1 ∈ S then e else (e.1,fill)

theorem same_keys (S : Finset P.PK) (l : List (P.PK × P.SK)) :
    (l.map (expose fill S)).map Prod.fst = l.map Prod.fst := by
  rw [List.map_map]
  exact List.map_congr_left fun x _ ↦ by
    dsimp only [Function.comp,expose]
    split <;> rfl

def respond (history : List P.PK) : Request U → Response U P n → Response U P n
  | .compromise _, .inl (.snapshot s) =>
    let l := s.held.take k
    let S := known b (history ++ l.map Prod.fst)
    .inl (.snapshot {s with held := l.map (expose fill S)})
  | _, y => y

def adapt (history : List P.PK) : Strategy U (Response U P n) → Strategy U (Response U P n)
  | .stop u => .stop u
  | .ask r next => .ask r fun y ↦ adapt (history ++ names k r y)
      (next (respond fill k b history r y))

def player (A : Veil.Player U P n) : Veil.Player U P n :=
  fun y ↦ adapt fill k b [] (A y)

theorem limited {a : Strategy U (Response U P n)} (lim : a.Within q)
    (history : List P.PK) : (adapt fill k b history a).Within q := by
  induction a generalizing q history with
  | stop => trivial
  | ask r next ih =>
    cases q with
    | zero => contradiction
    | succ q =>
      rw [adapt]
      exact fun _ ↦ ih _ (lim _) _

theorem query {A : Veil.Player U P n} (lim : Game.QueryBound A q) :
    Game.QueryBound (player fill k b A) q := fun y ↦ limited fill k b (lim y) _

theorem fixed {i : Target.Choice m q} {v : Target.ViewState (User m)}
    {a : Strategy (User m) (Response (User m) P n)} (ok : Target.Fixed i j v a)
    (history : List P.PK) : Target.Fixed i j v (adapt fill k b history a) := by
  induction a generalizing j v history with
  | stop => trivial
  | ask r next ih =>
    rw [Target.Fixed] at ok
    rw [adapt,Target.Fixed]
    exact ⟨ok.1,fun _ ↦ ih _ (ok.2 _) _⟩

theorem before {i : Target.Choice m q} {A : Veil.Player (User m) P n} (ok : Target.Before i A) :
    Target.Before i (player fill k b A) := fun y ↦ fixed fill k b (ok y) _

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.FirstKey
