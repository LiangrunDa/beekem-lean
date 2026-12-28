module

public import Proofs.BeeKEM.Security.VisibleRouteSquare
public import Proofs.BeeKEM.Security.SelectLevelsRedactTouch

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.VisibleRoute.Square

open Agreement IdealSecret SingleChallenge

variable {U Ω : Type} {P : Suite} {n : Nat}

private theorem missing (fill : P.SK) (k a j : Nat) {r : Request U} {y : Response U P n}
    (no : ¬ Redact.Present fill (column a j) r y) :
    Redact.deliver fill (plan U k a (j+1)) (row a j) r y =
      Redact.deliver fill (plan U k a j) (row a j) r y := by
  by_cases small : k ≤ column a j
  · apply Redact.deliver_eq
    intro x
    simp only [plan,change,ite_true,before,min_eq_left small,
      min_eq_left (small.trans (Nat.le_succ _))]
  have lt := lt_of_not_ge small
  have eq := Redact.absent fill k (row a j) (column a j) no
  refine Eq.trans ?_ (eq.trans ?_)
  · apply Redact.deliver_eq
    intro x
    simp [plan,change,Veil.row,min_eq_right (Nat.succ_le_of_lt lt)]
  · apply Redact.deliver_eq
    intro x
    simp [plan,before,Veil.row,min_eq_right lt.le]

private theorem same [DecidableEq U] (fill : P.SK) (G : Machine U Ω P n) (k : Nat)
    (ω : Coins Ω (Bits n)) (w : Nat → Bool) (a j b d : Nat)
    (st : Backend U Ω P) (s : Strategy U (Response U P n)) (bound : d ≤ row a j)
    (no : ¬ Redact.Seen fill (row a j - d) (column a j)
      (frames G k ω w b st (Redact.adapt fill (plan U k a j) d s))) :
    G.execute k ω w b st (Redact.adapt fill (plan U k a (j+1)) d s) =
      G.execute k ω w b st (Redact.adapt fill (plan U k a j) d s) := by
  induction s generalizing b d st with
  | stop => rfl
  | ask r next ih =>
    rw [Redact.adapt,frames] at no
    rw [Redact.adapt,Redact.adapt,Game.execute,Game.execute]
    dsimp only
    let ans := G.call k ω st r (resulting r (w b))
    rcases bound.eq_or_lt with eq | lt
    · subst d
      have absent : ¬ Redact.Present fill (column a j) r ans.reply := by
        intro present
        exact no ⟨⟨st,r,w b,ans⟩,by rw [Nat.sub_self]; rfl,present⟩
      have reply := missing fill k a j absent
      dsimp only [ans,resulting] at reply
      rw [reply]
      have later (y : Response U P n) :
          Redact.adapt fill (plan U k a (j+1)) (row a j + 1) (next y) =
            Redact.adapt fill (plan U k a j) (row a j + 1) (next y) := by
        apply Redact.adapt_eq
        intro t ht x
        simp only [plan,change,ite_eq_right (show t ≠ row a j by omega)]
      rw [later]
    · have reply : Redact.deliver fill (plan U k a (j+1)) d r ans.reply =
          Redact.deliver fill (plan U k a j) d r ans.reply :=
        Redact.deliver_eq fill (fun _ ↦ by simp only [plan,change,ite_eq_right lt.ne]) _ _
      dsimp only [ans,resulting] at reply
      rw [reply]
      congr 1
      apply ih _ _ _ _ lt
      rintro ⟨v,atv,yes⟩
      refine no ⟨v,?_,yes⟩
      rw [show row a j - d = row a j - (d+1) + 1 by omega,List.getElem?_cons_succ]
      exact atv

theorem pivotal {U Ω : Type} [DecidableEq U] {P : Suite} {n : Nat}
    (fill : P.SK) (D : Data U Ω P n) (f : Transform Ω n) (k : Nat)
    (ω : Coins Ω (Bits n)) (w : Nat → Bool) (a j : Nat) (A : Veil.Player U P n)
    (changed : (D.derived f).game.run (Redact.player fill (plan U k a (j+1)) A) k w ω ≠
      (D.derived f).game.run (Redact.player fill (plan U k a j) A) k w ω) :
    Redact.Seen fill (row a j) (column a j)
      (journal (D.derived f).game k ω w (Redact.player fill (plan U k a j) A)) :=
  Classical.byContradiction fun no ↦
    changed (same fill (D.derived f).game k ω w a j 0 0 _ _ (Nat.zero_le _) no)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.VisibleRoute.Square
