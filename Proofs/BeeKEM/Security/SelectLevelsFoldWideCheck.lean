module

public import Proofs.BeeKEM.Security.SelectLevelsFoldWideFollows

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

namespace Many

variable {u : Transcript (User m)} {lo hi : Nat} {B : Fin R → Table m q}

open Cost (Tick ViewBound scanBound)

variable (B : Fin R → Table m q) (k : Nat) (t : Transcript (User m))

def checkOne (i : Slot q) : Tick Bool :=
  let mark := t.log.any (Screen.challengeAt (i.val+1)) && t.log.any (Screen.updateAt (i.val+1))
  let j := search B k i t
  ⟨!mark || j.value.isSome,scanBound t.log.length 16 + j.steps + 6⟩

theorem one (i : Slot q) :
    (checkOne B k t i).value = true ↔ Screen.Marked i.val t → ∃ a, Matches (B a) k i t := by
  simp only [checkOne,Bool.or_eq_true,Bool.not_eq_true',← Bool.not_eq_true,Screen.marked_iff,
    exists_iff,imp_iff_not_or]

def check : Tick Bool := Cost.every (List.finRange (q+1)) (checkOne B k t)

theorem checked : (check B k t).value = true ↔ All B k t := by
  simp only [check,Cost.every_true,List.mem_finRange,forall_const,one,All]

def fee (m q R : Nat) := scanBound (q+1) (scanBound (q+1) 16 + searchFee m q R + 6)

theorem check_steps (len : t.log.length ≤ q+1) (views : ViewBound t.log (q+1)) :
    (check B k t).steps ≤ fee m q R :=
  Cost.every_steps List.length_finRange.le fun i _ ↦ Nat.add_le_add_right
    (Nat.add_le_add (Cost.scan_mono len le_rfl) (search_steps B k i t len views)) 6

theorem fee_poly {m q R : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q) (pr : PolyBound R) :
    PolyBound (fun z ↦ fee (m z) (q z) (R z)) :=
  let n := pq.add (PolyBound.const 1)
  Cost.scan_poly n (((Cost.scan_poly n (PolyBound.const 16)).add (search_poly pm pq pr)).add
    (PolyBound.const 6))

theorem pass : Game.Accept k true (EndFilter.accept (check B k) t) ↔
    Game.Accept k true t ∧ All B k t := by
  have eq : All B k (Public.visible t) ↔ All B k t := Iff.rfl
  change BeePred t.dag k t.log ∧ (t.guess && (check B k (Public.visible t)).value) = true ↔ _
  rw [Bool.and_eq_true,checked,eq,Game.Accept,and_assoc]

end Many

end Storage

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
