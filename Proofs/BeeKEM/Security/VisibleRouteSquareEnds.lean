module

public import Proofs.BeeKEM.Security.VisibleRouteSquare

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.VisibleRoute.Square

open Agreement IdealSecret SingleChallenge

theorem empty {U : Type} {P : Suite} {n : Nat} (fill : P.SK) (k : Nat)
    (A : Veil.Player U P n) :
    Redact.player fill (plan U k 0 0) A = Redact.player fill (Veil.quiet U) A :=
  funext fun _ ↦ Redact.adapt_eq fill _ fun d _ _ ↦ zero k d

theorem finish {U Ω : Type} [DecidableEq U] {P : Suite} {n k q : Nat}
    (fill : P.SK) (D : Data U Ω P n) (f : Transform Ω n) (ω : Coins Ω (Bits n))
    (w : Nat → Bool) (A : Veil.Player U P n) (lim : Game.QueryBound A (q+1))
    (cap : k ≤ q+2) :
    (D.derived f).game.run (Redact.player fill (plan U k (q+2) 0) A) k w ω =
      (D.derived f).game.run A k w ω := by
  apply Redact.original fill D f k ω w _ 0 (lim _)
  intro d _ lt x
  change k ≤ width k (q+2) 0 d
  rw [begin_eq,ite_eq_left (show d < q+2 by omega),min_eq_left cap]

private theorem gate {U : Type} [DecidableEq U] {P : Suite} {n : Nat}
    (fill : P.SK) (p : Veil.Plan U) (F : EndFilter.Test U) (d : Nat) (s : Observe.State U)
    (a : Strategy U (Response U P n)) :
    Redact.adapt fill p d (EndFilter.gate F s a) =
      EndFilter.gate F s (Redact.adapt fill p d a) := by
  induction a generalizing d s with
  | stop => rfl
  | ask r next ih => simp only [EndFilter.gate,Redact.adapt,ih]

theorem commute {U : Type} [DecidableEq U] {P : Suite} {n : Nat}
    (fill : P.SK) (p : Veil.Plan U) (F : EndFilter.Test U) (A : Veil.Player U P n) :
    Redact.player fill p (EndFilter.wrap F A) = EndFilter.wrap F (Redact.player fill p A) :=
  funext fun _ ↦ gate fill p F _ _ _

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.VisibleRoute.Square
