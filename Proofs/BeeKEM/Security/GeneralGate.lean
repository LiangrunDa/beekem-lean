module

public import Proofs.BeeKEM.Security.ScreenMatch

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Gate

open IdealSecret SingleChallenge

variable {U Ω : Type} {P : Suite} {n : Nat} (check : Nat → P.PK → Bool)

def Pass (op : Nat) (m : Patch P) : Prop :=
  ∀ v ∈ m.layers, ∀ p ∈ v.boxes.map Prod.fst, check op p = true

def inspect (op : Nat) (m : Patch P) : Bool :=
  m.layers.all fun v ↦ (v.boxes.map Prod.fst).all (check op)

theorem inspect_iff (op : Nat) (m : Patch P) :
    inspect check op m = true ↔ Pass check op m := by
  simp only [inspect, Pass, List.all_eq_true]

def pass (r : Request U) (y : Archive.Response U P n) : Bool :=
  match r with
  | .update _ =>
    match y with
    | .inl (.published _ entry) =>
      match entry.msg with
      | .update _ m _ => inspect check entry.id m
      | _ => true
    | _ => true
  | _ => true

def guard : Strategy U (Archive.Response U P n) → Strategy U (Archive.Response U P n)
  | .stop b => .stop b
  | .ask r next => .ask r fun y ↦
    if pass check r y then guard (next y) else .stop false

def player (A : Game.Player U (Archive.Response U P n)) : Game.Player U (Archive.Response U P n) :=
  fun y ↦ guard check (A y)

theorem within {a : Strategy U (Archive.Response U P n)} {q : Nat} (h : a.Within q) :
    (guard check a).Within q := by
  induction a generalizing q with
  | stop => trivial
  | ask r next ih =>
    cases q with
    | zero => contradiction
    | succ q =>
      rw [guard]
      intro y
      dsimp only
      split
      · exact ih y (h y)
      · trivial

theorem queries {A : Game.Player U (Archive.Response U P n)} {q : Nat}
    (h : Game.QueryBound A q) : Game.QueryBound (player check A) q :=
  fun y ↦ within check (h y)

theorem guard_commute (known : P.PK → Bool) (a : Strategy U (Archive.Response U P n)) :
    guard check (Screen.guard known a) = Screen.guard known (guard check a) := by
  induction a with
  | stop => rfl
  | ask r next ih =>
    rw [guard, Screen.guard, guard, Screen.guard]
    congr 1
    funext y
    split_ifs
    · exact ih y
    · rfl
    · rfl
    · rfl

theorem commute (known : P.PK → Bool) (A : Game.Player U (Archive.Response U P n)) :
    player check (Screen.player known A) = Screen.player known (player check A) :=
  funext fun y ↦ guard_commute check known (A y)

theorem pass_relay (g : Nat → Bits n → Bits n) (r : Request U)
    (b : Bool) (op : Nat) (y : Archive.Response U P n) :
    pass check r (Public.relay g r b op y) = pass check r y := by
  cases r <;> rfl

variable [DecidableEq U]

def Passed (y : Sample U P) : Prop :=
  ∀ i ∈ y.seen, ∀ u m ds, y.net.msg i = .update u m ds → Pass check i m

theorem redirect (I : Public.Inputs U P) (g : Nat → Bits n → Bits n) (k : Nat)
    (w : Nat → Bool) (s : Public.State U P) (j : Nat) (a : Strategy U (Archive.Response U P n)) :
    Public.redirect I g k w s j (guard check a) =
      guard check (Public.redirect I g k w s j a) := by
  induction a generalizing s j with
  | stop => rfl
  | ask r next ih =>
    rw [guard, Public.redirect, Public.redirect, guard]
    dsimp only
    congr 1
    funext y
    rw [pass_relay]
    split
    · exact ih _ _ _
    · rfl

theorem adapt (D : Data U Ω P n) (f : Transform Ω n) (k : Nat) (x : Ω) (w : Nat → Bool)
    (A : Game.Player U (Archive.Response U P n)) :
    D.adapt f k x w (player check A) = player check (D.adapt f k x w A) :=
  funext fun y ↦ redirect check (D.publicInputs x) (f x) k w (none, ∅) 0 (A y)

theorem follows {I : Public.Inputs U P} {a : Strategy U (Archive.Response U P n)}
    {k : Nat} {s : Public.State U P} {roots : Public.Root U P → Prop} {give : U → P.PK → Prop}
    (many : I.FollowsOpen k roots give s a) : I.FollowsOpen k roots give s (guard check a) := by
  induction a generalizing s with
  | stop => trivial
  | ask r next ih =>
    rw [guard]
    refine ⟨many.1, ?_⟩
    intro y
    dsimp only
    split
    · exact ih y (many.2 y)
    · trivial

theorem openMulti {I : Public.Inputs U P} {A : Game.Player U (Archive.Response U P n)}
    {k : Nat} {roots : Public.Root U P → Prop} {give : U → P.PK → Prop}
    (many : I.OpenMulti k A roots give) : I.OpenMulti k (player check A) roots give :=
  follows check many

end Proofs.BeeKEM.Security.Live.Gate
