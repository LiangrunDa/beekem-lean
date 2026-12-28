module

public import Proofs.BeeKEM.Security.SelectLevelsFilterTest
public import Proofs.BeeKEM.Security.SelectLevelsReserveMany

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.FilterBook

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} {d j k u v : Nat}

open Finset
open Reserve (Covers Protects Policy skip tip)

variable {L : Nat} (fill : P.SK) (D : Data (User m) Ω P n) (f : Transform Ω n)
    (k : Nat) (ω : Coins Ω (Bits n)) (w : Nat → Bool)

noncomputable def rule (m : Nat) (i : Slot q) (a : Fin (count q L)) : Choice m q :=
  ⟨i,book q L a⟩

theorem unchanged {l : List P.PK} (A : Veil.Player (User m) P n)
    (registered : ∀ x, D.initial ω.1 x ∈ l) (i : Slot q) (a : Fin (count q L)) :
    let G := (D.derived f).game
    Assigned k i a (G.run (Reserve.player (rule m i a) fill l A) k w ω) ↔ Assigned k i a (G.run A k w ω) := by
  intro G
  let d := rule m i a
  have help (B : Veil.Player (User m) P n) (hit : Assigned k i a (G.run B k w ω)) :
      Reserve.Ready d l (journal G k ω w B) :=
    Reserve.ready_of registered ((fits_iff (Timing.actual_derived D k ω w B f)).mp hit.2.1).2
  have eq : Assigned k i a (G.run (Reserve.player d fill l A) k w ω) ∨ Assigned k i a (G.run A k w ω) →
      G.run (Reserve.player d fill l A) k w ω = G.run A k w ω :=
    fun hits ↦ Reserve.same fill d D f k ω w _ 0 l _ (hits.imp (help _) (help _))
  exact ⟨fun hit ↦ (eq (.inl hit)) ▸ hit,fun hit ↦ (eq (.inr hit)).symm ▸ hit⟩

variable {k} {i : Target.Choice m q} {A : Veil.Player (User m) P n}
    (a : Fin (count q L))

theorem aligned {t u : Transcript (User m)} (pos : 0 < k)
    (rel : Reserve.Aligned (rule m i.2.2.1 a) t (EndFilter.accept (test i.2.2.1 k a) u))
    (log : Timing.EntryLog u.dag u.log) (atI : Target.At i 0 u.log) :
    Game.Accept 1 true t ↔ Assigned k i.2.2.1 a u := by
  rw [← tested,← rel.guess]
  refine ⟨fun h ↦ h.2,fun yes ↦ ⟨?_,yes⟩⟩
  have ok := (tested i.2.2.1 k a u).mp (rel.guess.symm.trans yes)
  have ext : Reserve.More (rule m i.2.2.1 a) u.dag t.log u.log := rel.dag ▸ rel.log
  rw [show t.dag = u.dag from rel.dag]
  refine ext.safe_of log ok.1.1.1.1 pos ?_
  intro x j e ask
  rw [(atI.index ask).2.2]
  exact ((fits_iff log.toActual).mp ok.2.1).1

theorem score (pos : 0 < k) (ok : Target.Before i A)
    {l : List P.PK} (registered : ∀ x, D.initial ω.1 x ∈ l) :
    let G := (D.derived f).game
    let d := rule m i.2.2.1 a
    let B := Reserve.collect d fill (Collect.book (D.keys ω.1).sk l)
      (EndFilter.wrap (test i.2.2.1 k a) A)
    Game.Accept 1 true (G.run (Narrow.player fill 0 1 B) k w ω) ↔
      Assigned k i.2.2.1 a (G.run A k w ω) := by
  have rel := Reserve.actual fill (rule m i.2.2.1 a) D f k ω w pos l
    (EndFilter.wrap (test i.2.2.1 k a) A)
  dsimp only at rel
  rw [Reserve.commute,EndFilter.actual] at rel
  exact (aligned a pos rel (Timing.entries_derived D k ω w _ f)
    ((Reserve.before fill _ ok l).run D f k ω w)).trans
      (unchanged fill D f k ω w A registered _ a)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.FilterBook
