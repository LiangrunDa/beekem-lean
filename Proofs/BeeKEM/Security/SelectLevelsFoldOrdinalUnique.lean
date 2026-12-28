module

public import Proofs.BeeKEM.Security.SelectLevelsFoldOrdinalKeyFee

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable {F : Mask m q} {i j : Slot q} {t : Transcript (User m)} {hh : 0 < h}

namespace Adaptive

open Finset
open Neighborhood (Coord)
open Cost (Tick ViewBound)

variable {a k N L : Nat}

namespace Ordinal

open Turns (atSlot)

variable {b : User m} {r : Transcript (User m)} {c : Nat}

variable {c d : Coord m q}

def valid (t : Transcript (User m)) : Coord m q → Prop
  | .inl _ => True
  | .inr j => IsUpdate t.log (j.val+1)

theorem valid_need (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t)
    (mem : c ∈ need hh i t) : valid t c := by
  cases c with
  | inl => trivial
  | inr j =>
    have yes : j ∈ Cuts.old hh i t := inr_mem_disjSum.mp mem
    have on : (TracePlan.required hh i t).leaves.row j = true :=
      TracePlan.mem_chosen.mp (mem_toRight.mp (mem_erase.mp yes).2)
    exact SharedRows.issued run hit.2.2 (of_decide_eq_true on)

theorem valid_avoid (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t)
    (mem : c ∈ avoid k i t) : valid t c := by
  cases c with
  | inl => trivial
  | inr j =>
    obtain ⟨x,up,_⟩ := held_ne run hit (j := j) (inr_mem_disjSum.mp mem)
    exact ⟨x,up⟩

theorem key_pos (run : Replay.RealLog q hh k t) (up : IsUpdate t.log (j.val+1)) :
    0 < (key t (.inr j)).2.val := by
  obtain ⟨x,rot⟩ := up
  rw [key_of run rot,index_eq (issued_le run rot)]
  exact Turns.pos_at rot

theorem key_inj (run : Replay.RealLog q hh k t) (one : valid t c) (two : valid t d)
    (eq : key t c = key t d) : c = d := by
  rcases c with b|j <;> rcases d with x|l
  · exact congrArg Sum.inl (congrArg Prod.fst eq)
  · have pos := key_pos run (j := l) two
    rw [← eq] at pos
    exact (Nat.lt_irrefl _ pos).elim
  · have pos := key_pos run (j := j) one
    rw [eq] at pos
    exact (Nat.lt_irrefl _ pos).elim
  obtain ⟨x,a⟩ := one
  obtain ⟨y,b⟩ := two
  rw [key_of run a,key_of run b,Prod.mk.injEq] at eq
  obtain ⟨rfl,same⟩ := eq
  rw [Fin.ext_iff,index_eq (issued_le run a),index_eq (issued_le run b)] at same
  exact congrArg Sum.inr (same_slot run a b same)

end Ordinal

end Adaptive

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
