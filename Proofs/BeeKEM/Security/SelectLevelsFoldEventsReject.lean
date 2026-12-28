module

public import Proofs.BeeKEM.Security.SelectLevelsFoldEventsClose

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

open Cost (ViewBound scanBound scan_poly)
open Wide.Select.Meter (first_steps first_value)
open Storage (rows)
variable {N : Nat}

variable (B : Fin N → Storage.Table m q) (h k : Nat) (i : Slot q) (t : Transcript (User m))

def reject : Tick Bool :=
  let ok := Cost.check t.dag k t.log
  let mark := t.log.any (Screen.challengeAt (i.val+1)) && t.log.any (Screen.updateAt (i.val+1))
  let j := search B h k i t
  ⟨ok.value && mark && !j.value.isSome,ok.steps + scanBound t.log.length 16 + j.steps + 7⟩

theorem reject_iff : t.guess = true ∧ (reject B h k i t).value = true ↔
    Screen.Accept k i.val t ∧ ¬ ∃ j, Works (B j) h k i t := by
  rw [← exists_iff]
  simp only [reject,Bool.and_eq_true,Cost.check_iff,← Screen.marked_iff,
    Bool.not_eq_true',Bool.not_eq_true,Screen.Accept,Game.Accept]
  tauto

theorem rejected : EndFilter.scored (reject B h k i) k t ↔
    Screen.Accept k i.val t ∧ ¬ ∃ j, Works (B j) h k i t := by
  rw [← reject_iff,EndFilter.scored,Game.Accept]
  exact ⟨fun h ↦ ⟨h.1.2,h.2⟩,fun a ↦ ⟨((reject_iff B h k i t).mp a).1.1,a.2⟩⟩

theorem reject_steps (len : t.log.length ≤ q+1) (views : ViewBound t.log (q+1)) :
    (reject B h k i t).steps ≤ testFee m q h N + 1 :=
  Nat.succ_le_succ (test_steps B h k i t len views)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.OperationTrace
