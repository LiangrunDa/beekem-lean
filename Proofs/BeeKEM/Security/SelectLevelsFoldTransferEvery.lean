module

public import Proofs.BeeKEM.Security.SelectLevelsFoldTransferClose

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

open Storage.Many (Follows)
namespace Multiple
variable {B : Fin N → Storage.Table m q}

def All (B : Fin N → Storage.Table m q) (h k : Nat) (t : Transcript (User m)) : Prop :=
  ∀ i : Slot q, Screen.Marked i.val t → ∃ a, Works (B a) h k i t

theorem All.moves (pos : 0 < h) (sim : Follows t r) (yes : All B h k t) : All B h k r := by
  intro i hit
  obtain ⟨a,good⟩ := yes i (sim.asked _ hit)
  have same : Same t r := ⟨sim.dag.symm,Phase.events sim.edits⟩
  exact ⟨a,sim.matches_iff.mp good.1,(same.safe pos _ _).mp good.2⟩

variable (B : Fin N → Storage.Table m q) (h k : Nat) (t : Transcript (User m))

def checkOne (i : Slot q) : Tick Bool :=
  let mark := t.log.any (Screen.challengeAt (i.val+1)) && t.log.any (Screen.updateAt (i.val+1))
  let j := search B h k i t
  ⟨!mark || j.value.isSome,scanBound t.log.length 16 + j.steps + 6⟩

theorem one (i : Slot q) :
    (checkOne B h k t i).value = true ↔ Screen.Marked i.val t → ∃ a, Works (B a) h k i t := by
  simp only [checkOne,Bool.or_eq_true,Bool.not_eq_true',← Bool.not_eq_true,Screen.marked_iff,
    exists_iff,imp_iff_not_or]

def check : Tick Bool := Cost.every (List.finRange (q+1)) (checkOne B h k t)

theorem checked : (check B h k t).value = true ↔ All B h k t := by
  simp only [check,Cost.every_true,List.mem_finRange,forall_const,one,All]

def fee (m q h N : Nat) := scanBound (q+1) (scanBound (q+1) 16 + searchFee m q h N + 6)

theorem check_steps (len : t.log.length ≤ q+1) (views : ViewBound t.log (q+1)) :
    (check B h k t).steps ≤ fee m q h N :=
  Cost.every_steps List.length_finRange.le fun i _ ↦ Nat.add_le_add_right
    (Nat.add_le_add (Cost.scan_mono len le_rfl) (search_steps B h k i t len views)) 6

theorem fee_poly {m q h N : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (pr : PolyBound N) :
    PolyBound (fun z ↦ fee (m z) (q z) (h z) (N z)) :=
  let n := pq.add (PolyBound.const 1)
  Cost.scan_poly n (((Cost.scan_poly n (PolyBound.const 16)).add (search_poly pm pq ph pr)).add
    (PolyBound.const 6))

end Multiple

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.OperationTrace
