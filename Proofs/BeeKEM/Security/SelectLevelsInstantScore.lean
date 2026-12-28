module

public import Proofs.BeeKEM.Security.SelectLevelsInstantSim

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Instant

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} [DecidableEq U] {d j k u v : Nat}

open Reserve (Policy skip)

variable (fill : P.SK) {p : Rule U} (D : Data U Ω P n) (f : Transform Ω n)
    (ω : Coins Ω (Bits n)) (w : Nat → Bool)

theorem preserves {A : Veil.Player U P n} (ok : Available p A) :
    let G := (D.derived f).game
    Game.Accept 1 true (G.run (wrap fill p A) 1 w ω) ↔
      Game.Accept 1 true (G.run A 1 w ω) := by
  intro G
  have rel : Veil.Aligned (G.run (wrap fill p A) 1 w ω)
      (G.run (EndFilter.wrap (Veil.test 1) A) 1 w ω) :=
    simulate fill D f ω w 0 (G.init 1 ω).1
      ((ok (G.init 1 ω).2).gate (Veil.test 1) Observe.start) (D.empty_sourced _)
  rw [EndFilter.actual] at rel
  constructor
  · intro hit
    have h := rel.guess.symm.trans hit.2
    rw [EndFilter.accept] at h
    have both := Bool.and_eq_true_iff.mp h
    exact ⟨(Cost.check_iff _ _ _).mp both.2,both.1⟩
  intro hit
  apply rel.accept
  exact ⟨hit.1,Bool.and_eq_true_iff.mpr ⟨hit.2,(Cost.check_iff _ _ _).mpr hit.1⟩⟩

variable {p : Rule (User m)} {B : Collect.Bag P → Veil.Player (User m) P n}

def preface (p : Rule (User m)) (B : Collect.Bag P → Veil.Player (User m) P n) :=
  Reserve.preload (Reserve.ids m) (fun l ↦ wrap fill p (B l))

theorem strict (ok : ∀ l, Available p (B l)) :
    Strict p (preface fill p B) :=
  ⟨_,rfl,fun l y ↦ exact_wrap fill (ok l) y⟩

theorem preface_iff (D : Data (User m) Ω P n) (ok : ∀ l, Available p (B l)) :
    let G := (D.derived f).game
    Game.Accept 1 true (G.run (preface fill p B) 1 w ω) ↔
      Game.Accept 1 true (G.run (Reserve.preload (Reserve.ids m) B) 1 w ω) := by
  apply (Reserve.preload_iff D f ω w (Reserve.ids m) (fun l ↦ wrap fill p (B l))).trans
  apply Iff.trans _ (Reserve.preload_iff D f ω w (Reserve.ids m) B).symm
  exact preserves fill D f ω w (ok _)

theorem supply {α : Type} [Policy (User m) α] (d : α) (k : Nat) (l : Collect.Bag P)
    (A : Veil.Player (User m) P n) :
    Available (flags d) (Redact.overlay fill k (Veil.limit (Narrow.top _ k)
      (Reserve.collect d fill l A))) :=
  fun y ↦ ((gather d fill l (A y)).cap _ _).extend fill k y none

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Instant
