module

public import Proofs.BeeKEM.Security.SelectLevelsAuthorsReal

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

namespace TracePlan

open Origin

variable {v : BeeKEM.Sample (User m) P} {t : Transcript (User m)}
    {x : Draw P m q h} {hh : 0 < h} {u : User m} {τ : Tape P} {i : Slot q}

theorem separated_keys (alloc : Allocated hh x v) (inj : Function.Injective (table x)) :
    SeparatedKeys v.net v.ops v.seen where
  owner b d j l p hj hl one two := by
    have first : IssuedAt v.net v.ops v.seen p (.person b j) := ⟨hj,one⟩
    have other : IssuedAt v.net v.ops v.seen p (.person d l) := ⟨hl,two⟩
    have same := Option.some.inj (Lineage.same_place alloc inj first other)
    exact (alloc.bound.injective hh (used_of_issued hj) (used_of_issued hl) same).1
  layer _ _ _ _ := layer_unique alloc inj
  dummy _ _ _ _ := spare_unique alloc inj

theorem ordered_current_reentry (alloc : Allocated hh x v)
    (inj : Function.Injective (table x)) (log : Roster.Aligned v t.dag t.log)
    (mem : i.val+1 ∈ v.seen) (sent : v.ops (i.val+1) = .update u τ)
    (order : Ordered i t) :
    ∀ b, Ancestor.Current v.net v.ops v.seen (i.val+1) b := by
  have sep := separated_keys alloc inj
  have ok := ((ordered_iff log mem).mp order).checked_of_separated
    (v.net.dag.event_subset v.closed mem) (v.net.dag.event_closed _) v.honest sep
  exact fun _ ↦ ok.current_of_separated v.closed v.honest sep mem sent

end TracePlan

namespace Replay.RealLog

open TracePlan

variable {hh : 0 < h} {i j : Slot q} {k : Nat} {t : Transcript (User m)}
    (run : RealLog q hh k t) (up : IsUpdate t.log (i.val+1))

include run up

theorem roster_required : roster i t ⊆ chosen (required hh i t) := by
  cases run with
  | mk K e f x y w B limit room inj =>
    exact contains_members hh K e f k i x y w B limit room inj up

theorem count_extra :
    TracePlan.count hh i t + 1 = (members i t).card + (extra hh i t).card := by
  cases run with
  | mk K e f x y w B limit room inj =>
    exact exact_count hh K e f k i x y w B limit room inj up

variable (order : Ordered i t)
include order

theorem ordered_roster : chosen (required hh i t) = roster i t := by
  cases run with
  | mk K e f x y w B limit room inj =>
    let D := generate m q h hh K e
    obtain ⟨mem,_,_,sent⟩ := Lineage.update hh K e f k x y w B i up
    have alloc := allocated_derived hh K e f k x y w B limit room
    have log := Roster.aligned_derived D k (x,y) w B f
    rw [required_eq hh K e f k i x y w B limit room inj up]
    exact (current_iff log mem alloc sent inj).mp
      (ordered_current_reentry alloc inj log mem sent order)

theorem ordered_extra : extra hh i t = ∅ :=
  sdiff_eq_empty_iff_subset.mpr (run.ordered_roster up order).subset

theorem ordered_count : TracePlan.count hh i t + 1 = (members i t).card := by
  rw [run.count_extra up,run.ordered_extra up order,card_empty,add_zero]

theorem ordered_bound : TracePlan.count hh i t ≤ m :=
  Nat.le_of_succ_le_succ ((run.ordered_count up order).trans_le (members_le i t))

end Replay.RealLog

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
