module

public import Proofs.BeeKEM.Security.GeneralLiveReplies
public import Proofs.BeeKEM.Security.LiveDerivedTree

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Screen

open IdealSecret SingleChallenge

variable {U Ω T V : Type} {P : Suite} {n : Nat}

variable (known : P.PK → Bool)

def pass (r : Request U) (reply : Archive.Response U P n) : Bool :=
  (Archive.snapshotReply r reply).all fun z ↦ z.2.held.all fun pair ↦ known pair.1

theorem pass_iff (r : Request U) (reply : Archive.Response U P n) :
    pass known r reply = true ↔ ∀ u z, (u,z) ∈ Archive.snapshotReply r reply →
      ∀ p ∈ z.held.map Prod.fst, known p = true := by
  simp [pass, List.all_eq_true, List.mem_map, Prod.forall]

def guard : Strategy U (Archive.Response U P n) → Strategy U (Archive.Response U P n)
  | .stop b => .stop b
  | .ask r next => .ask r fun y ↦
    if pass known r y then guard (next y) else .stop false

def player (A : Game.Player U (Archive.Response U P n)) : Game.Player U (Archive.Response U P n) :=
  fun x ↦ guard known (A x)

theorem within {a : Strategy U (Archive.Response U P n)} {q : Nat} (h : a.Within q) :
    (guard known a).Within q := by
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
    (h : Game.QueryBound A q) : Game.QueryBound (player known A) q :=
  fun y ↦ within known (h y)

theorem pass_relay (g : Nat → Bits n → Bits n) (r : Request U)
    (b : Bool) (op : Nat) (y : Archive.Response U P n) :
    pass known r (Public.relay g r b op y) = pass known r y := by
  cases r <;> rfl

variable [DecidableEq U]

theorem redirect (I : Public.Inputs U P) (g : Nat → Bits n → Bits n) (k : Nat)
    (w : Nat → Bool) (s : Public.State U P) (j : Nat) (a : Strategy U (Archive.Response U P n)) :
    Public.redirect I g k w s j (guard known a) =
      guard known (Public.redirect I g k w s j a) := by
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
    D.adapt f k x w (player known A) = player known (D.adapt f k x w A) :=
  funext fun y ↦ redirect known (D.publicInputs x) (f x) k w (none, ∅) 0 (A y)

end Proofs.BeeKEM.Security.Live.Screen
