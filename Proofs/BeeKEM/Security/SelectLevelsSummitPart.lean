module

public import Proofs.BeeKEM.Security.SelectLevelsSummitGuard

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Summit

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω Y : Type} [DecidableEq U] {d j k u v : Nat}

open Wide.Select.Common.Pack
variable {c : Nat}

def test (c : Nat) : EndFilter.Test U := fun t ↦
  ⟨decide (top t.log = c),Cost.scanBound t.log.length 6 + 3⟩

omit [DecidableEq U] in
theorem priced (c q : Nat) :
    EndFilter.priced (test (U := U) c) q (Cost.scanBound q 6 + 3) :=
  fun _ le _ ↦ Nat.add_le_add_right (Cost.scan_mono le (le_refl 6)) _

def part (c : Nat) (A : Game.Player U Y) :=
  (guard c).apply false (EndFilter.wrap (test c) A)

theorem ceiling_part (c : Nat) (A : Game.Player U Y) :
    LateKeys.Ceiling c (part c A) :=
  capped _ _

variable (D : Data U Ω P n) (f : Transform Ω n)
    (k : Nat) (ω : Coins Ω (Bits n)) (w : Nat → Bool)

theorem guard_accept (c : Nat) (A : Veil.Player U P n) :
    let G := (D.derived f).game
    Game.Accept k true (G.run ((guard c).apply false A) k w ω) →
      Game.Accept k true (G.run A k w ω) := by
  intro G yes
  have out : Live.Monitor.Outcome (G.run A k w ω)
      (fun b ↦ G.run ((guard c).apply b A) k w ω) :=
    (guard c).outcome G k ω w 0 _ _ _
  rcases out with same|⟨_,_,_,bad⟩
  · dsimp only at same
    rwa [same false] at yes
  dsimp only at bad
  rw [bad] at yes
  exact (Bool.false_ne_true yes.2).elim

theorem accept (c : Nat) (A : Veil.Player U P n) :
    let t := (D.derived f).game.run A k w ω
    Game.Accept k true ((D.derived f).game.run (part c A) k w ω) ↔
      Game.Accept k true t ∧ top t.log = c := by
  intro t
  let G := (D.derived f).game
  let B := EndFilter.wrap (test c) A
  have eq : G.run B k w ω = EndFilter.accept (test c) t :=
    EndFilter.actual (test c) k ω w D f A
  have check : Game.Accept k true (G.run B k w ω) ↔
      Game.Accept k true t ∧ top t.log = c := by
    rw [eq]
    simp only [Game.Accept,EndFilter.accept,Public.visible,test,Bool.and_eq_true,
      and_assoc]
    exact and_congr Iff.rfl (and_congr Iff.rfl ⟨of_decide_eq_true,decide_eq_true⟩)
  refine ⟨fun yes ↦ check.mp (guard_accept D f k ω w c B yes),fun yes ↦ ?_⟩
  have le : top (G.run B k w ω).log ≤ c := by
    rw [eq]
    exact yes.2.le
  have same : G.run (part c A) k w ω = G.run B k w ω :=
    kept D f k ω w 0 _ Observe.start (B (G.init k ω).2) (Observe.fits_start D ω.1) le
  exact same.symm ▸ check.mpr yes

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Summit
