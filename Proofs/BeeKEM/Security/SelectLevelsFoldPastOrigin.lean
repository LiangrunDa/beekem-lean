module

public import Proofs.BeeKEM.Security.SelectLevelsFoldShortResult

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Accounting

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Finset TracePlan

variable {P : Suite} {n m q h : Nat} {hh : 0 < h} {k d j l : Nat}
    {t : Transcript (User m)} {i : Slot q} {s : View} {b : User m}

open Neighborhood (Coord)
open Online
open Subview (collect others children)
variable {a : Coord m q} {r : Slot q}

def localOrigin (i : Slot q) (t : Transcript (User m)) : Coord m q → Prop
  | .inl b => b ∈ people i t
  | .inr j => j.val+1 ∈ t.dag.atEvent (i.val+1) ∧ IsUpdate t.log (j.val+1)

variable (run : Replay.RealLog q hh k t) (up : IsUpdate t.log (i.val+1))
include run up

theorem roster_origin (on : a ∈ roster i t) : localOrigin i t a := by
  cases a with
  | inl b =>
    obtain ⟨x,hx,eq⟩ := mem_image.mp on
    unfold TracePlan.address TracePlan.coordinate at eq
    split at eq
    · cases eq
      exact run.members_people up hx
    contradiction
  | inr r =>
    have use := row_recent.mp (run.roster_recent up on)
    obtain ⟨b,sent⟩ := use.1
    exact ⟨(use.2 b sent).1,use.1⟩

theorem origin_lift (seen : r.val+1 ∈ t.dag.atEvent (i.val+1)) (on : localOrigin r t a) :
    localOrigin i t a := by
  cases a with
  | inl => exact Subview.people_mono run up seen on
  | inr => exact ⟨t.dag.event_subset (t.dag.event_closed _) seen on.1,on.2⟩

theorem collected_origin (on : a ∈ collect t d i) : localOrigin i t a := by
  induction d generalizing i with
  | zero => exact roster_origin run up (mem_erase.mp on).2
  | succ d ih =>
    rw [collect] at on
    rcases mem_union.mp on with here|there
    · exact roster_origin run up (mem_erase.mp here).2
    obtain ⟨r,edge,old⟩ := mem_biUnion.mp there
    exact origin_lift run up (mem_insert_of_mem (Subview.before edge))
      (ih (Subview.child_update run up edge) old)

theorem necessary_origin (on : a ∈ chosen (required hh i t)) : localOrigin i t a := by
  by_cases eq : a = .inr i
  · subst a
    exact ⟨mem_insert_self ..,up⟩
  exact collected_origin run up (Subview.cover run up (mem_erase.mpr ⟨eq,on⟩))

theorem initial_people : Cuts.initial hh i t ⊆ people i t :=
  fun _ on ↦ necessary_origin run up (mem_toLeft.mp on)

theorem old_past (on : r ∈ Cuts.old hh i t) :
    r.val+1 ∈ t.dag.past (i.val+1) ∧ IsUpdate t.log (r.val+1) := by
  obtain ⟨ne,live⟩ := mem_erase.mp on
  have yes := necessary_origin run up (mem_toRight.mp live)
  exact ⟨(mem_insert.mp yes.1).resolve_left fun eq ↦ ne (Fin.ext (Nat.succ.inj eq)),yes.2⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Accounting
