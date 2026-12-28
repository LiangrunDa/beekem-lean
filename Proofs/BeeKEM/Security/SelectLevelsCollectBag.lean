module

public import Proofs.BeeKEM.Security.SelectLevelsCollectHead

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Collect

open MeasureTheory IdealSecret SingleChallenge
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} {d j k u v : Nat}

abbrev Bag (P : Suite) := List (P.PK × P.SK)

def probe (c : Nat) : Request U → Response U P n → Option (U × P.PK)
  | .update x, .inl (.published _ e) =>
    if c < e.id then e.msg.fresh.map (fun t ↦ (x,t.2)) else none
  | _, _ => none

def learn (l : Bag P) : Response U P n → Bag P
  | .inl (.snapshot z) => z.held.head?.toList ++ l
  | _ => l

def advance (c : Nat) (l : List P.PK) (r : Request U) (y : Response U P n) :=
  match probe c r y with
  | none => l
  | some (_,p) => p :: l

def book (sk : P.PK → P.SK) (l : List P.PK) : Bag P := l.map fun p ↦ (p,sk p)

variable (fill : P.SK)

def cached (l : Bag P) (p : P.PK) := (l.lookup p).getD fill

theorem recalled (sk : P.PK → P.SK) (l : List P.PK) :
    cached fill (book sk l) = FirstKey.table fill sk l.toFinset := by
  funext p
  induction l with
  | nil => simp [cached,book,FirstKey.table]
  | cons x l ih =>
    by_cases eq : p = x
    · subst x
      simp [cached,book,FirstKey.table]
    unfold cached book FirstKey.table at *
    simpa [List.lookup_cons,eq,show (p == x) = false from beq_eq_false_iff_ne.mpr eq] using ih

def masked (l : List P.PK) : Request U → Response U P n → Response U P n
  | .compromise _, .inl (.snapshot z) =>
    .inl (.snapshot {z with held := z.held.map (FirstKey.expose fill l.toFinset)})
  | _, y => y

variable (c : Nat)

def adapt (l : List P.PK) : Strategy U (Response U P n) → Strategy U (Response U P n)
  | .stop u => .stop u
  | .ask r next => .ask r fun y ↦
    adapt (advance c l r y) (next (masked fill l r y))

def player (A : Veil.Player U P n) : Veil.Player U P n := fun y ↦ adapt fill c [] (A y)

def gather (l : Bag P) : Strategy U (Response U P n) → Strategy U (Response U P n)
  | .stop u => .stop u
  | .ask r next => .ask r fun y ↦
    let a := next (FirstKey.answer (cached fill l) r y)
    match probe c r y with
    | none => gather l a
    | some (x,_) => .ask (.compromise x) fun z ↦ gather (learn l z) a

def collect (A : Veil.Player U P n) : Veil.Player U P n := fun y ↦ gather fill c [] (A y)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Collect
