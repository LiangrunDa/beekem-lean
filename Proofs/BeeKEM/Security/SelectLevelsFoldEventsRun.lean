module

public import Proofs.BeeKEM.Security.SelectLevelsFoldEventsMain

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.OperationTrace

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single

variable {P : Suite} {n m q h : Nat} {U R σ Ω : Type} {d j k u v : Nat}
    {t r : Transcript (User m)} {i : Slot q} {hh : 0 < h}

open Storage (Screens)
variable {p : Instant.Rule (User m)} {F : EndFilter.Test (User m)}
    {a : Target.Choice m q} {A : Veil.Player (User m) P n}

variable (fill : P.SK) (D : Data (User m) Ω P n) (f : Transform Ω n)
    (ω : Coins Ω (Bits n)) (w : Nat → Bool)

theorem instant (screen : Screens p k i F) (pos : 0 < k) :
    let G := (D.derived f).game
    Game.Accept k true (G.run (EndFilter.wrap F A) k w ω) →
    Same (G.run (Instant.player fill p k F A) 1 w ω) (G.run A k w ω) := by
  intro G hit
  let B := fun l ↦ Instant.base fill p k F l A
  let l := Collect.book (D.keys ω.1).sk ((Reserve.ids m).reverse.map (D.initial ω.1))
  have ok := Instant.supply fill p k l (EndFilter.wrap F A)
  exact (preloaded D f ω w (Reserve.ids m) (fun l ↦ Instant.wrap fill (Instant.flags p) (B l))).trans
    ((wrapped fill D f ω w ok).trans (main fill D f ω w screen pos hit))

theorem run (screen : Screens p k a.2.2.1 F) (pos : 0 < k) (ok : Target.Before a A) (d : Nat) :
    let G := (D.derived f).game
    let B := Instant.Delay.player d (Instant.player fill p k F A)
    let t := G.run B 1 w ω
    let r := G.run (EndFilter.wrap F A) k w ω
    (Game.Accept 1 true t ↔ Game.Accept k true r) ∧
      (Game.Accept 1 true t → Same t r) := by
  intro G B t r
  have same : Game.Accept 1 true t ↔ Game.Accept k true r :=
    (Instant.Delay.accept D f 1 ω w d _ true).trans
      ((Instant.preface_iff fill f ω w D
        (fun l ↦ Instant.supply fill p k l (EndFilter.wrap F A))).trans
        (Storage.run fill D f ω w screen pos ok))
  refine ⟨same,fun hit ↦ ?_⟩
  have rel := (execute D f 1 ω w 0 d (G.init 1 ω).1
    (Instant.player fill p k F A (G.init 1 ω).2)).trans (instant fill D f ω w screen pos (same.mp hit))
  unfold r
  rw [EndFilter.actual]
  exact ⟨rel.dag,rel.log⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.OperationTrace
