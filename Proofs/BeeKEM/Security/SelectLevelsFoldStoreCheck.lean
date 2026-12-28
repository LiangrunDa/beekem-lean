module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSheetAll

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

namespace Storage

open Agreement
open Phase.Private.Single
open Reserve (Covers Protects skip tip)
open EndFilter (Test)

variable {Ω : Type} {k Q : Nat} {i : Slot q} {p : Instant.Rule (User m)} {F : Test (User m)}
    {t : Transcript (User m)} {x : User m}

def Fits (p : Instant.Rule (User m)) (k : Nat) (i : Slot q) (t : Transcript (User m)) : Prop :=
  Protects p t.dag t.log (i.val+1) ∧ Covers p k t

def Screens (p : Instant.Rule (User m)) (k : Nat) (i : Slot q) (F : Test (User m)) :=
  ∀ t, Timing.Actual t.dag t.log → (EndFilter.accept F t).guess = true →
    Screen.Accept k i.val t ∧ Fits p k i t

variable (fill : P.SK) (D : Data (User m) Ω P n) (f : Transform Ω n)
    (ω : Coins Ω (Bits n)) (w : Nat → Bool)

theorem unchanged (ok : Screens p k i F) {l : List P.PK}
    (A : Veil.Player (User m) P n) (registered : ∀ x, D.initial ω.1 x ∈ l) :
    let G := (D.derived f).game
    (EndFilter.accept F (G.run (Reserve.player p fill l A) k w ω)).guess = true ↔
      (EndFilter.accept F (G.run A k w ω)).guess = true := by
  intro G
  let hit := fun (t : Transcript (User m)) ↦ (EndFilter.accept F t).guess = true
  have ready (B : Veil.Player (User m) P n) (yes : hit (G.run B k w ω)) :
      Reserve.Ready p l (journal G k ω w B) :=
    Reserve.ready_of registered (ok _ (Timing.actual_derived D k ω w B f) yes).2.2
  have eq : hit (G.run (Reserve.player p fill l A) k w ω) ∨ hit (G.run A k w ω) →
      G.run (Reserve.player p fill l A) k w ω = G.run A k w ω :=
    fun hits ↦ Reserve.same fill p D f k ω w _ 0 l _ (hits.imp (ready _) (ready _))
  exact ⟨fun yes ↦ (eq (.inl yes)) ▸ yes,fun yes ↦ (eq (.inr yes)).symm ▸ yes⟩

theorem aligned {a : Target.Choice m q} (ok : Screens p k a.2.2.1 F)
    {t u : Transcript (User m)} (pos : 0 < k)
    (rel : Reserve.Aligned p t (EndFilter.accept F u))
    (log : Timing.EntryLog u.dag u.log) (atI : Target.At a 0 u.log) :
    Game.Accept 1 true t ↔ (EndFilter.accept F u).guess = true := by
  rw [← rel.guess]
  refine ⟨fun h ↦ h.2,fun yes ↦ ⟨?_,yes⟩⟩
  obtain ⟨hit,safe,_⟩ := ok _ log.toActual (rel.guess.symm.trans yes)
  have ext : Reserve.More p u.dag t.log u.log := rel.dag ▸ rel.log
  rw [show t.dag = u.dag from rel.dag]
  refine ext.safe_of log hit.1.1 pos ?_
  intro x j e ask
  rw [(atI.index ask).2.2]
  exact safe

end Storage

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
