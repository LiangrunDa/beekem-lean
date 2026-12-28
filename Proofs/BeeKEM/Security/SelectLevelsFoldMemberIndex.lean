module

public import Proofs.BeeKEM.Security.SelectLevelsFoldMemberEntry

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Accounting

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Finset TracePlan

variable {P : Suite} {n m q h : Nat} {hh : 0 < h} {k d j l : Nat}
    {t : Transcript (User m)} {i : Slot q} {s : View} {b : User m}

open Proximity

variable {v : BeeKEM.Sample (User m) P} {a : User m}

open Neighborhood (Coord)
open Online

def index (v : BeeKEM.Sample (User m) P) (t : Transcript (User m)) (j : Nat) :=
  (entry t j,(v.ops j).author)

variable (log : Roster.Aligned v t.dag t.log) (auth : Authored v.net v.ops v.seen)
include log auth

theorem entry_strict (hj : j ∈ v.seen) (hl : l ∈ v.seen) (lt : j < l)
    (first : leaves t j = some b) (last : leaves t l = some b)
    (same : (v.ops j).author = (v.ops l).author) :
    entry t j < j ∧ j < entry t l := by
  have live := (removal_info hl ((leaves_iff log hl).mpr last)).2
  have past := auth.order j hj l hl lt same
  obtain ⟨d,hd,later,join⟩ := rejoined (v.closed _ hl) past ((leaves_iff log hj).mpr first) live
  refine ⟨entry_lt log hj,?_⟩
  rw [entry,show targetOf t l = b by simp [targetOf,last]]
  exact later.trans_le (visible_join log hl hd join)

theorem index_injective (sub : s ⊆ v.seen) :
    Set.InjOn (index v t) ↑(removals t s) := by
  intro j hj l hl same
  obtain ⟨seen,b,left⟩ := removed_at.mp hj
  obtain ⟨old,x,right⟩ := removed_at.mp hl
  obtain ⟨number,author⟩ := Prod.mk.inj same
  have eq : b = x := (entry_facts log (sub seen) left).1.symm.trans
    ((congrArg (receiver v t) number).trans (entry_facts log (sub old) right).1)
  subst x
  rcases lt_trichotomy j l with lt|eq|gt
  · obtain ⟨low,high⟩ := entry_strict log auth (sub seen) (sub old) lt left right author
    exact ((low.trans high).ne number).elim
  · exact eq
  obtain ⟨low,high⟩ := entry_strict log auth (sub old) (sub seen) gt right left author.symm
  exact ((low.trans high).ne number.symm).elim

theorem not_self (hj : j ∈ v.seen) (del : leaves t j = some b) : (v.ops j).author ≠ b := by
  intro eq
  have gone := (removal_info hj ((leaves_iff log hj).mpr del)).1
  exact auth.other j hj (eq.symm ▸ gone)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Accounting
