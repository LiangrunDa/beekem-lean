module

public import Proofs.BeeKEM.Security.SelectLevelsInstantStamp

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

open Reserve (tip)

def PrivateTips (p : Rule U) (t : Transcript U) : Prop :=
  ∀ u j i, Query.challenge u j i ∈ t.log → ∀ x, 0 < tip t.dag t.log i x →
    p x (tip t.dag t.log i x) = true

def Accept (p : Rule U) (t : Transcript U) := PrivateTips p t ∧ t.guess = true

variable {p : Rule (User m)} {t : Transcript (User m)} {seen : User m → View}

theorem Stamped.iff (stamp : Stamped p none seen t) (log : Timing.EntryLog t.dag t.log) :
    BeePred t.dag 1 t.log ↔ PrivateTips p t := by
  constructor
  · intro ok u j i hit x pos
    have up := (Reserve.tip_mem pos).2
    by_contra h
    have free := Bool.eq_false_iff.mpr h
    exact (Reserve.immediate_iff log pos up).mp
      (ok u j i hit x _ (stamp.all x _ up pos free)) rfl
  intro hidden u j i hit x s leak o mem
  obtain ⟨e,pos,free,up,rfl⟩ := (stamp.only x s leak).resolve_left fun h ↦ nomatch h.1
  apply (Reserve.immediate_iff log pos up).mpr _ o mem
  intro eq
  have late := hidden u j i hit x (eq ▸ pos)
  rw [← eq,free] at late
  contradiction

variable (D : Data (User m) Ω P n) (f : Transform Ω n) (ω : Coins Ω (Bits n)) (w : Nat → Bool)

theorem exact_iff {A : Veil.Player (User m) P n} (ok : ∀ y, Exact p none (A y)) :
    let t := (D.derived f).game.run A 1 w ω
    Game.Accept 1 true t ↔ Accept p t := by
  let G := (D.derived f).game
  have stamp := stamped D f ω w 0 (G.init 1 ω).1 (ok (G.init 1 ω).2)
  exact and_congr_left' (stamp.iff (Timing.entries_derived D 1 ω w A f))

def initial (D : Data (User m) Ω P n) (seed : Ω) : Collect.Bag P :=
  Collect.book (D.keys seed).sk ((Reserve.ids m).reverse.map (D.initial seed))

theorem preloaded {B : Collect.Bag P → Veil.Player (User m) P n}
    (ok : ∀ l y, Exact p none (B l y)) :
    let G := (D.derived f).game
    Game.Accept 1 true (G.run (Reserve.preload (Reserve.ids m) B) 1 w ω) ↔
      Accept p (G.run (B (initial D ω.1)) 1 w ω) :=
  (Reserve.preload_iff D f ω w (Reserve.ids m) B).trans (exact_iff D f ω w (ok _))

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Instant
