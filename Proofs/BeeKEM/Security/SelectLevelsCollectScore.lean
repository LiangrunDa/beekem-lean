module

public import Proofs.BeeKEM.Security.SelectLevelsCollectBound

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Collect

open MeasureTheory IdealSecret SingleChallenge
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} [DecidableEq U] {d j k u v : Nat}

variable (fill : P.SK) (c : Nat) (D : Data U Ω P n) (f : Transform Ω n)
    (k : Nat) (ω : Coins Ω (Bits n)) (w : Nat → Bool)

theorem actual (pos : 0 < k) (A : Veil.Player U P n) :
    let G := (D.derived f).game
    Aligned c (G.run (Narrow.player fill c 1 (collect fill c A)) k w ω)
      (G.run (player fill c A) k w ω) :=
  simulate fill c D f k ω w pos 0 ((D.derived f).game.init k ω).1 Observe.start []
    (A ((D.derived f).game.init k ω).2) ⟨Observe.fits_start _ _,fun _ _ _ h ↦ nomatch h⟩

theorem score (pos : 0 < k) {A : Veil.Player U P n} (ok : LateKeys.Ceiling c A) :
    Game.Accept 1 true ((D.derived f).game.run (LateKeys.sanitize fill c
      (inner fill c k A)) 1 w ω) ↔
      Game.Accept k true ((D.derived f).game.run (player fill c A) k w ω) := by
  have le : 1 ≤ k := pos
  have eq := (Narrow.rebuilt fill c 1 k D f ω w
    (collect fill c (EndFilter.wrap (Veil.test k) A))).1
  rw [min_eq_left le] at eq
  unfold inner
  rw [(Narrow.run D f ω w le _).accept,eq]
  have rel := actual fill c D f k ω w pos (EndFilter.wrap (Veil.test k) A)
  dsimp only at rel
  rw [commute,EndFilter.actual] at rel
  constructor
  · intro yes
    have h := Bool.and_eq_true_iff.mp (rel.guess.symm.trans yes.2)
    exact ⟨(Cost.check_iff _ _ _).mp h.2,h.1⟩
  · intro yes
    refine ⟨rel.log.safe ?_ pos ?_,rel.guess.trans ?_⟩
    · rw [rel.dag]
      exact yes.1
    · have cap : LateKeys.Ceiling c (player fill c A) := fun y ↦ original fill c (ok y) []
      exact fun x i e mem ↦ cap.actual D f k ω w _ _ _ (rel.log.challenge x i e mem)
    · exact Bool.and_eq_true_iff.mpr ⟨yes.2,(Cost.check_iff _ _ _).mpr yes.1⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Collect
