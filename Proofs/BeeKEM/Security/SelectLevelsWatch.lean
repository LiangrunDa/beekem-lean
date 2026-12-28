module

public import Proofs.BeeKEM.Security.SelectLevelsAdmit

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable (M : Profile m q) (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (f : Transform (Draw P m q h) n) (k : Nat) (A : Derived.Tagged P n m q)
    (x : Draw P m q h) (p : ReadTree.Policy (Bits n))
    (limit : ∀ tags, Game.QueryBound (A tags) (q+1))
    (room : Nat.clog 2 (q+2) < h)

include limit room

theorem watched_true :
    let D := generate m q h hh K e
    let t := Screen.view D f k (A (Derived.tags x)) x p
    (Screen.view D f k (watched M A x) x p).guess = true ↔
      t.guess = true ∧ M.Admitted hh k t (HeaderLog.equalities (table x)) := by
  intro D t
  let B := A (Derived.tags x)
  let read := known (book M.leaves x)
  let gate := check M (table x)
  let C := Gate.player gate B
  let w : Nat → Bool := fun _ ↦ false
  constructor
  · intro hit
    have eq := watched_positive M hh K e f k A x p hit
    refine ⟨(congrArg Transcript.guess eq).symm.trans hit, ?_⟩
    change Screen.view D f k (Gate.player gate (Screen.player read B)) x p = t at eq
    rw [Gate.commute] at eq
    obtain ⟨y,_,right⟩ := Screen.simulate read D f k C x p
    change Screen.view D f k (Screen.player read C) x p = t at eq
    have guess : ((D.derived f).game.run (Screen.player read C) k w (x,y)).guess = true := by
      change (Public.visible _).guess = true
      rw [← right]
      unfold watched monitor at hit
      rw [Gate.commute] at hit
      exact hit
    have both := Screen.run read D k (x,y) w (D.adapt f k x w C)
    have listed : Screen.Listed read (Archive.snapshots D k (x,y) w (D.adapt f k x w C)) := by
      rw [D.adapt_run, Screen.adapt] at guess
      exact by_contra fun bad ↦ Bool.false_ne_true ((both.2 bad).symm.trans guess)
    have screened : (D.derived f).game.run (Screen.player read C) k w (x,y) =
        (D.derived f).game.run C k w (x,y) := by
      rw [D.adapt_run,D.adapt_run,Screen.adapt]
      exact both.1 listed
    rw [screened] at guess
    obtain ⟨same,snaps⟩ := Gate.positive gate D k (x,y) w f B guess
    change Screen.view D f k (Screen.player read C) x p =
      Public.visible ((D.derived f).game.run (Screen.player read C) k w (x,y)) at right
    rw [← eq, right, screened, same]
    apply (Profile.admitted_iff hh M k K e f x y w B (limit _) room).mpr
    exact ⟨Gate.passed_of_true gate D k (x,y) w f B guess, snaps ▸ listed⟩
  · rintro ⟨hit,ok⟩
    have ready : Ready M hh K e f B k x (fun u ↦ u = t) := by
      intro y same
      exact (Profile.admitted_iff hh M k K e f x y w B (limit _) room).mp (same.symm ▸ ok)
    have eq := (Gate.view_both_iff gate read D f k B x (fun u ↦ u = t)
      (fun u same ↦ same ▸ hit) (fun y score ↦ (ready y score).1)
      (fun y score ↦ (ready y score).2) p).mp rfl
    exact (congrArg Transcript.guess eq).trans hit

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
