module

public import Proofs.BeeKEM.Security.SelectLevelsLeafProofCost

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.LeafProof

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick ViewBound scanBound scan_poly)
open Neighborhood (Coord value)
open TracePlan (required Contains)
open BoundedProfile (restrict without)
open AncestorCheck (Token Candidate clash linked age)
open Levels.Retention (level)

variable {t : Transcript (User m)} {i j : Slot q} {c : Coord m q}
    {hh : 0 < h} {k d r l v : Nat} {M N : Profile m q} {B : Profile m q}
    {a : Address m q h} {x : User m} {s : View} {u : Option (Slot q)}

variable {p : Fin (h+1)}

def pointer (p : Fin (h+1)) : Coord m q → Address m q h
  | .inl x => init x
  | .inr j => if pos : 0 < p.val then focus j ⟨p.val-1,by omega⟩ else init 0

theorem pointer_iff (pos : 0 < p.val) (M : Profile m q) (c : Coord m q) :
    M.mark (pointer p c) = true ↔ Bands.threshold p.val c ≤ level M c := by
  cases c with
  | inl x =>
    rw [pointer,init,Profile.mark,Bands.threshold,min_eq_left pos,level]
    cases M.initial x <;> decide
  | inr j =>
    simp only [pointer,dite_eq_left pos,focus,Profile.mark,decide_eq_true_eq,Bands.threshold,level]
    omega

theorem blocked_iff (run : Replay.RealLog q hh k t) (pos : 0 < p.val) :
    level (Evidence.byLog q h k t).optimal c < Bands.threshold p.val c ↔
      ¬ (base t (pointer p c)).leaves.OutsideWallet t.log k := by
  rw [← base_iff run,pointer_iff pos,not_le]

theorem clash_of_le (le : Contains M N) (bad : clash N t k x s u) : clash M t k x s u := by
  cases u with
  | none => exact ⟨le.1 x bad.1,bad.2⟩
  | some j => exact ⟨⟨le.leaves.2 _ bad.1.1,bad.1.2⟩,bad.2⟩

theorem clash_of_mark (bad : clash (base t a) t k x s u)
    (ok : (Evidence.byLog q h 0 t).Valid M) (on : M.mark a = true) :
    clash M t k x s u := clash_of_le (TracePlan.least ok on) bad

theorem prefix_valid (run : Replay.RealLog q hh k t) (i : Slot q) :
    (Evidence.byLog q h 0 t).Valid (Profile.through m h i) := by
  have all := (Strata.flat_graded m q (Fin.last h)).valid run
  simpa only [Evidence.trim,Retention.asProfile,Strata.flat,Fin.val_last,min_self,Profile.through]
    using all.trim i

theorem prefix_clash (run : Replay.RealLog q hh k t) (pos : 0 < p.val)
    (seen : c ∈ Cover.touched i t.log) (bad : clash (base t (pointer p c)) t k x s u) :
    clash (Profile.through m h i) t k x s u := by
  apply clash_of_mark bad (prefix_valid run i)
  cases c with
  | inl => rfl
  | inr j =>
    have lt := Replay.Nearby.before (t := t) seen
    simp only [pointer_iff pos,Bands.threshold,level,Profile.through,ite_eq_left lt.le]
    exact Nat.le_of_lt_succ p.isLt

theorem row_le (run : Replay.RealLog q hh k t) {w : Fin h}
    (bad : clash (base t (focus j w)) t k x s (some i)) : i ≤ j := by
  have why := clash_of_mark bad (prefix_valid run j)
    (by simp [Profile.through,Profile.mark,focus,w.isLt])
  exact Profile.through_le (of_decide_eq_true why.1.1)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.LeafProof
