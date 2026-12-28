module

public import Proofs.BeeKEM.Security.SelectLevelsFoldEventsSearch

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

def classify : Tick (Fin (N+1)) :=
  let j := search B h k i t
  ⟨(finSuccEquiv N).symm j.value,j.steps + 3⟩

def test : Tick Bool :=
  let ok := Cost.check t.dag k t.log
  let mark := t.log.any (Screen.challengeAt (i.val+1)) && t.log.any (Screen.updateAt (i.val+1))
  let j := search B h k i t
  ⟨ok.value && mark && j.value.isSome,ok.steps + scanBound t.log.length 16 + j.steps + 6⟩

theorem test_iff : (test B h k i t).value = true ↔
    BeePred t.dag k t.log ∧ Screen.Marked i.val t ∧ (search B h k i t).value.isSome = true := by
  simp only [test,Bool.and_eq_true,Cost.check_iff,← Screen.marked_iff,and_assoc]

theorem tested : EndFilter.scored (test B h k i) k t ↔
    Screen.Accept k i.val t ∧ ∃ j, Works (B j) h k i t := by
  rw [EndFilter.scored,test_iff,exists_iff,Screen.Accept,Game.Accept]
  tauto

theorem sound (log : Timing.Actual t.dag t.log)
    (yes : (EndFilter.accept (test B h k i) t).guess = true) :
    Screen.Accept k i.val t ∧ Storage.Fits (Storage.code B i (classify B h k i (Public.visible t)).value) k i t := by
  obtain ⟨guess,pass⟩ := Bool.and_eq_true_iff.mp yes
  obtain ⟨safe,mark,some⟩ := (test_iff B h k i t).mp pass
  obtain ⟨j,eq⟩ := Option.isSome_iff_exists.mp some
  refine ⟨⟨⟨safe,guess⟩,mark⟩,?_⟩
  change Storage.Fits (Storage.code B i (classify B h k i t).value) k i t
  simp only [Storage.code,classify,Equiv.apply_symm_apply,eq,Option.elim_some]
  exact (Storage.matches_iff _ log).mp (found _ _ _ _ _ eq).1

def testFee (m q h N : Nat) :=
  Cost.checkBound (q+1) (q+1) + scanBound (q+1) 16 + searchFee m q h N + 6

theorem safe (yes : EndFilter.scored (test B h k i) k t) :
    Safe h (Storage.code B i (classify B h k i t).value) (extend m i) t := by
  obtain ⟨j,eq⟩ := Option.isSome_iff_exists.mp ((test_iff B h k i t).mp yes.2).2.2
  simp only [Storage.code,classify,Equiv.apply_symm_apply,eq,Option.elim_some]
  exact (found _ _ _ _ _ eq).2

theorem test_steps (len : t.log.length ≤ q+1) (views : ViewBound t.log (q+1)) :
    (test B h k i t).steps ≤ testFee m q h N :=
  Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add
    (Cost.check_steps len views) (Cost.scan_mono len le_rfl)) (search_steps B h k i t len views)) 6

theorem test_poly_fee {m q h N : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (pr : PolyBound N) :
    PolyBound (fun z ↦ testFee (m z) (q z) (h z) (N z)) :=
  let n := pq.add (PolyBound.const 1)
  (((Cost.check_poly n n).add (scan_poly n (PolyBound.const 16))).add
    (search_poly pm pq ph pr)).add (PolyBound.const 6)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.OperationTrace
