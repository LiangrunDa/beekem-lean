module

public import Proofs.BeeKEM.Security.SelectLevelsFoldStoreSearch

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

open Cost (Tick ViewBound someOf someOf_steps scanBound scan_poly)
open Wide.Select.Meter.Log (Tables records extract extract_value extract_steps extractBound
  extract_poly fits testAll testAll_steps testBound testAll_value test_poly
  rotated rotated_value rotated_steps)
open Lottery.Audit (issued issued_steps issued_value issueBound)
open Wide.Select.Meter (first_steps first_value)

variable (B : Fin R → Table m q) (k : Nat) (i : Slot q) (t : Transcript (User m))

def classify : Tick (Fin (R+1)) :=
  let j := search B k i t
  ⟨(finSuccEquiv R).symm j.value,j.steps + 3⟩

def code (B : Fin R → Table m q) (i : Slot q) (a : Fin (R+1)) : Instant.Rule (User m) :=
  ((finSuccEquiv R) a).elim (fun _ _ ↦ false) (fun j ↦ rows (B j) i)

def test : Tick Bool :=
  let ok := Cost.check t.dag k t.log
  let mark := t.log.any (Screen.challengeAt (i.val+1)) && t.log.any (Screen.updateAt (i.val+1))
  let j := search B k i t
  ⟨ok.value && mark && j.value.isSome,ok.steps + scanBound t.log.length 16 + j.steps + 6⟩

theorem test_iff : (test B k i t).value = true ↔
    BeePred t.dag k t.log ∧ Screen.Marked i.val t ∧ (search B k i t).value.isSome = true := by
  simp only [test,Bool.and_eq_true,Cost.check_iff,← Screen.marked_iff,and_assoc]

theorem tested : EndFilter.scored (test B k i) k t ↔
    Screen.Accept k i.val t ∧ ∃ j, Matches (B j) k i t := by
  rw [EndFilter.scored,test_iff,exists_iff,Screen.Accept,Game.Accept]
  tauto

theorem sound (log : Timing.Actual t.dag t.log)
    (yes : (EndFilter.accept (test B k i) t).guess = true) :
    Screen.Accept k i.val t ∧ Fits (code B i (classify B k i (Public.visible t)).value) k i t := by
  obtain ⟨guess,pass⟩ := Bool.and_eq_true_iff.mp yes
  obtain ⟨safe,mark,some⟩ := (test_iff B k i t).mp pass
  obtain ⟨j,eq⟩ := Option.isSome_iff_exists.mp some
  refine ⟨⟨⟨safe,guess⟩,mark⟩,?_⟩
  change Fits (code B i (classify B k i t).value) k i t
  simp only [code,classify,Equiv.apply_symm_apply,eq,Option.elim_some]
  exact (matches_iff _ log).mp (found _ _ _ _ eq)

def testFee (m q R : Nat) :=
  Cost.checkBound (q+1) (q+1) + scanBound (q+1) 16 + searchFee m q R + 6

theorem test_steps (len : t.log.length ≤ q+1) (views : ViewBound t.log (q+1)) :
    (test B k i t).steps ≤ testFee m q R :=
  Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add
    (Cost.check_steps len views) (Cost.scan_mono len le_rfl)) (search_steps B k i t len views)) 6

theorem test_poly_fee {m q R : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q) (pr : PolyBound R) :
    PolyBound (fun z ↦ testFee (m z) (q z) (R z)) :=
  let n := pq.add (PolyBound.const 1)
  (((Cost.check_poly n n).add (scan_poly n (PolyBound.const 16))).add
    (search_poly pm pq pr)).add (PolyBound.const 6)

end Storage

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
