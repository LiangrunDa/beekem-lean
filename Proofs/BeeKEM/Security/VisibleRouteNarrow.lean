module

public import Proofs.BeeKEM.Security.VisibleRouteAffordable

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.VisibleRoute.Narrow

open Agreement IdealSecret SingleChallenge

variable {U : Type} {P : Suite} {n v : Nat}

private theorem trim (p : Veil.Plan U) (cap : ∀ d x, (p d x).value ≤ v)
    (d : Nat) (r : Request U) (y : Response U P n) :
    Veil.trim p d r (Veil.trim (Levels.Narrow.top U v) d r y) = Veil.trim p d r y := by
  cases r with
  | compromise x =>
    rcases y with a|_
    · cases a <;> simp only [Veil.trim,Levels.Narrow.top,List.take_take,min_eq_left (cap d x)]
    rfl
  | _ => rfl

private theorem twice (p : Veil.Plan U) (cap : ∀ d x, (p d x).value ≤ v)
    (d : Nat) (a : Strategy U (Response U P n)) :
    Veil.cap (Levels.Narrow.top U v) d (Veil.cap p d a) = Veil.cap p d a := by
  induction a generalizing d with
  | stop => rfl
  | ask r next ih => simp only [Veil.cap,trim p cap,ih]

theorem limit {U Ω : Type} [DecidableEq U] {P : Suite} {n v k : Nat}
    (D : Data U Ω P n) (f : Transform Ω n)
    (ω : Coins Ω (Bits n)) (w : Nat → Bool) (p : Veil.Plan U) (A : Veil.Player U P n)
    (le : v ≤ k) (cap : ∀ d x, min (p d x).value k ≤ v) :
    Public.visible ((D.derived f).game.run (Veil.limit p A) v w ω) =
      Public.visible ((D.derived f).game.run (Veil.limit p A) k w ω) := by
  rcases le.eq_or_lt with rfl|lt
  · rfl
  have small : ∀ d x, (p d x).value ≤ v :=
    fun d x ↦ (min_le_iff.mp (cap d x)).resolve_right lt.not_ge
  have eq : Veil.limit (Levels.Narrow.top U v) (Veil.limit p A) = Veil.limit p A :=
    funext fun _ ↦ twice p small _ _
  have same := Levels.Narrow.run D f ω w le (Veil.limit p A)
  dsimp only at same
  rw [eq] at same
  exact Public.visible_eq ⟨same.dag,same.log,same.guess⟩ rfl

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.VisibleRoute.Narrow
