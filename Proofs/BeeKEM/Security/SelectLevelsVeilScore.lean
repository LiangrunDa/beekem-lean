module

public import Proofs.BeeKEM.Security.SelectLevelsVeilRun

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Veil

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} [DecidableEq U] {d j k u v : Nat}

def test (k : Nat) : EndFilter.Test U := fun t ↦ Cost.check t.dag k t.log

variable (p : Plan U) (k : Nat)

def guard (A : Player U P n) := run p (EndFilter.wrap (test k) A)

theorem gate (F : EndFilter.Test U) (d : Nat) (s : Observe.State U)
    (a : Strategy U (Response U P n)) :
    cap p d (EndFilter.gate F s a) = EndFilter.gate F s (cap p d a) := by
  induction a generalizing d s with
  | stop => rfl
  | ask r next ih => simp only [EndFilter.gate,cap,ih]

theorem commute (F : EndFilter.Test U) (A : Player U P n) :
    limit p (EndFilter.wrap F A) = EndFilter.wrap F (limit p A) :=
  funext fun _ ↦ gate p F _ _ _

theorem score (D : Data U Ω P n) (f : Transform Ω n) (ω : Coins Ω (Bits n))
    (w : Nat → Bool) (A : Player U P n) :
    Game.Accept k true ((D.derived f).game.run (guard p k A) k w ω) ↔
      Game.Accept k true ((D.derived f).game.run (limit p A) k w ω) := by
  have rel := actual p D f k ω w (EndFilter.wrap (test k) A)
  rw [commute,EndFilter.actual] at rel
  constructor
  · intro hit
    have h := rel.guess.symm.trans hit.2
    rw [EndFilter.accept] at h
    have yes := Bool.and_eq_true_iff.mp h
    exact ⟨(Cost.check_iff _ _ _).mp yes.2,yes.1⟩
  · intro hit
    apply rel.accept
    exact ⟨hit.1,Bool.and_eq_true_iff.mpr ⟨hit.2,(Cost.check_iff _ _ _).mpr hit.1⟩⟩

theorem fixed {i : Target.Choice m q} {v : Target.ViewState (User m)}
    {a : Strategy (User m) (Response (User m) P n)} (ok : Target.Fixed i j v a)
    (p : Plan (User m)) (d : Nat) (g : Cache (User m) P) :
    Target.Fixed i j v (route p d g a) := by
  induction a generalizing j v d g with
  | stop => trivial
  | ask r next ih =>
    rw [Target.Fixed] at ok
    rw [route,Target.Fixed]
    have adv : Target.advance v (send p d r) = Target.advance v r := by
      cases r with
      | compromise =>
        rw [send]
        split
        · rcases v with ⟨_|_,_⟩ <;> rfl
        · rfl
      | _ => rfl
    rw [adv]
    refine ⟨?_,fun y ↦ ih _ (ok.2 _) _ _⟩
    cases r with
    | compromise =>
      rw [send]
      split
      · exact fun _ _ h ↦ nomatch h
      · exact ok.1
    | _ => exact ok.1

theorem before {i : Target.Choice m q} {A : Player (User m) P n} (ok : Target.Before i A)
    (p : Plan (User m)) (k : Nat) :
    Target.Before i (guard p k A) :=
  fun y ↦ fixed (Family.FinalTests.fixed i (ok y) (test k) Observe.start) p 0 none

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Veil
