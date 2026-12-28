module

public import Proofs.BeeKEM.Security.ScreenScore

@[expose] public section

namespace Proofs.BeeKEM.Security.Live

open IdealSecret SingleChallenge

variable {U Ω T V : Type} {P : Suite} {n : Nat}

namespace Data

variable [DecidableEq U] (D : Data U Ω P n)

def unchanged : Transform Ω n := fun _ _ y ↦ y

omit [DecidableEq U] in
theorem relay_unchanged (x : Ω) (r : Request U) (b : Bool) (i : Nat)
    (z : Archive.Response U P n) :
    Public.relay (unchanged x) r b i z = z := by
  cases z with
  | inl v => cases r <;> cases b <;> rfl
  | inr y => cases r <;> cases b <;> cases y <;> rfl

theorem original : D.derived unchanged = D.controller.source := by
  unfold derived
  simp only [relay_unchanged]
  have same {y : Option (Bits n)} (x : Ω) (i : Nat) : Option.map (unchanged x i) y = y := by
    cases y <;> rfl
  simp only [same]
  rfl

theorem original_run (k : Nat) (w : Nat → Bool) (x : Coins Ω (Bits n))
    (A : Game.Player U (Archive.Response U P n)) :
    (D.derived unchanged).game.run A k w x = D.controller.source.game.run A k w x := by
  rw [original]

end Data

end Proofs.BeeKEM.Security.Live
