module

public import Proofs.BeeKEM.Security.SelectLevelsFoldMatchAll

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

variable {j : Slot q} {N R : Nat} {b : User m}

open Cost (Tick ViewBound scanBound)

variable (B : Fin R → Table m q) (k : Nat) (i : Slot q) (t : Transcript (User m))

def reject : Tick Bool :=
  let ok := Cost.check t.dag k t.log
  let mark := t.log.any (Screen.challengeAt (i.val+1)) && t.log.any (Screen.updateAt (i.val+1))
  let j := search B k i t
  ⟨ok.value && mark && !j.value.isSome,ok.steps + scanBound t.log.length 16 + j.steps + 7⟩

theorem reject_iff : t.guess = true ∧ (reject B k i t).value = true ↔
    Screen.Accept k i.val t ∧ ¬ ∃ j, Matches (B j) k i t := by
  rw [← exists_iff]
  simp only [reject,Bool.and_eq_true,Cost.check_iff,← Screen.marked_iff,
    Bool.not_eq_true',Bool.not_eq_true,Screen.Accept,Game.Accept]
  tauto

theorem rejected : EndFilter.scored (reject B k i) k t ↔
    Screen.Accept k i.val t ∧ ¬ ∃ j, Matches (B j) k i t := by
  rw [← reject_iff,EndFilter.scored,Game.Accept]
  exact ⟨fun h ↦ ⟨h.1.2,h.2⟩,fun h ↦ ⟨((reject_iff B k i t).mp h).1.1,h.2⟩⟩

theorem reject_steps (len : t.log.length ≤ q+1) (views : ViewBound t.log (q+1)) :
    (reject B k i t).steps ≤ testFee m q R + 1 :=
  Nat.succ_le_succ (test_steps B k i t len views)

end Storage

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
