module

public import Proofs.BeeKEM.Security.SelectLevelsFoldEventsCost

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

theorem preserve (screen : Screens p k a.2.2.1 F) (pos : 0 < k)
    (ok : Target.Before a A) (d : Nat) {Q : Nat} (i : Slot Q) (hh : 0 < h)
    (clear : ∀ t, EndFilter.scored F k t → Safe h p i t) :
    let G := (D.derived f).game
    let B := Instant.Delay.player d (Instant.player fill p k F A)
    let t := Public.visible (G.run B 1 w ω)
    Game.Accept 1 true t → Safe h p i t := by
  intro G B t hit
  obtain ⟨same,rel⟩ := run fill D f ω w screen pos ok d
  have yes := same.mp hit
  have kept := rel hit
  rw [EndFilter.actual] at yes kept
  let r := Public.visible (G.run A k w ω)
  have x : Same t r := ⟨kept.dag,kept.log⟩
  exact (x.safe hh p i).mpr (clear r ((EndFilter.scored_iff _ _ _).mp yes))

theorem denied {Q : Nat} {B : Veil.Player (User m) P n}
    (i : Slot Q) (hh : 0 < h) (lim : Game.QueryBound B (Q+1))
    (ord : Instant.Ordered p B)
    (clear : let t := Public.visible ((D.derived f).game.run B 1 w ω)
      Game.Accept 1 true t → Safe h p i t) :
    ¬ EndFilter.scored (AncestorCheck.audit h 1 i) 1
      (Public.visible ((D.derived f).game.run B 1 w ω)) := by
  intro good
  have ledger := ord.ledger D f ω w
  exact unsafe_of_audit (p := p) hh ⟨ledger.registered,ledger.only,ledger.all⟩
    (Instant.separate_of_aligned (Roster.aligned_derived D 1 ω w B f))
    (Timing.entries_derived D 1 ω w B f) (lim.length (D.derived f).game 1 w ω)
    good (clear good.1)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.OperationTrace
