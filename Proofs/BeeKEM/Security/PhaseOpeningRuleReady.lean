module

public import Proofs.BeeKEM.Security.PhaseOpeningRuleCheck
public import Proofs.BeeKEM.Security.PhaseOpeningReady

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Opening

open Wide Wide.Select

variable {m q k c e : Nat} {x a b : User m} {i j : Wide.Slot q}
    {s : View} {qs : List (Query (User m))} {g : DAG} {t : Transcript (User m)}

namespace PublicRule

open Wide.Select.Common.Pack

variable {U : Type} {d : Option Nat} {u y : U} {r z : Query U}
    {log : List (Query U)} {j₀ : Nat} {flag : Bool}

open IdealSecret SingleChallenge

variable {P : Suite} {Ω : Type} {n h : Nat} {A : Wide.Player P n m}
  {F : Syntax.Form (User m)}

theorem verified (ok : verify F = true) (play : F.Allows A)
    (D : Data (User m) Ω P n) (f : Transform Ω n)
    (k : Nat) (w : Nat → Bool) (ω : Coins Ω (Bits n)) :
    let t := (D.derived f).game.run A k w ω
    ∃ x d, Tracks x d t.dag t.log := by
  have hit := play.derived k D f ω.1 ω.2 w
  have z := verify_tracks ok hit (serial_derived D f A k w ω) (chronology D f A k w ω)
  exact z

def Certified (A : Wide.Player P n m) : Prop :=
  Grammar A ∨ ∃ F : Syntax.Form (User m), verify F = true ∧ F.Allows A

theorem Certified.good (ok : Certified A) (D : Data (User m) Ω P n) (f : Transform Ω n)
    (k : Nat) (w : Nat → Bool) (ω : Coins Ω (Bits n)) (i : Wide.Slot q) :
    let t := (D.derived f).game.run A k w ω
    t.guess = true → Screen.Marked i.val t → Interval.Good i t := by
  rcases ok with direct | ⟨F,verifiedF,play⟩
  · exact direct.good D f k w ω i
  intro t _ mark
  obtain ⟨x,d,tracks⟩ := verified verifiedF play D f k w ω
  exact tracks.good (Timing.entries_derived D k ω w A f) mark

variable (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (f : Transform (Draw P m q h) n) (k : Nat)

theorem ready (limit : Game.QueryBound A (q+1)) (room : Nat.clog 2 (q+2) < h)
    (ok : Certified A) (x : Draw P m q h) :
    Ready (plan m q k) hh K e f A k x := by
  apply Select.Menu.ready_of_required _ _ _ _ _ _ _ _ limit room
  intro i y score
  exact (ok.good _ _ _ _ _ i score.1.2 score.2).covers k

theorem ready_of_verify (ok : verify F = true) (play : F.Allows A)
    (limit : F.limit ≤ q+1) (room : Nat.clog 2 (q+2) < h) (x : Draw P m q h) :
    Ready (plan m q k) hh K e f A k x :=
  ready hh K e f k (fun y ↦ (play.bound y).mono limit) room (.inr ⟨F,ok,play⟩) x

end PublicRule

end Opening
end Proofs.BeeKEM.Security.Live.Phase
