module

public import Proofs.BeeKEM.Security.SelectLevelsUncachedClear

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Uncached

open MeasureTheory IdealSecret SingleChallenge
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} {d j k u v : Nat}

open Neighborhood (Coord)
open AncestorCheck (clash)
open Finset

variable {i j : Slot q} {t : Transcript (User m)} {x : User m} {s : View}

open Lineage (leafAddress)
open HeaderLog (Equality Faithful label)

variable {same : Equality m q h} {a : Coord m q}

theorem touched {hh : 0 < h} (log : Timing.EntryLog t.dag t.log)
    (hit : Screen.Accept k i.val t) :
    flags hh same k i t ⊆ Cover.touched i t.log := by
  rintro (x|j) mem
  · obtain ⟨_,leak⟩ := LeafChoice.mem_exposed.mp (LeafChoice.blocked_subset k t (blocked mem))
    exact Cover.of_leak leak
  obtain ⟨_,_,_,_,_,up,_⟩ := prior mem
  exact Cover.of_update (strict log hit mem) up

def quota (m : Nat) (i : Slot q) := min (q-1) ((m+1)+i.val)

theorem quota_le (m : Nat) (i : Slot q) : quota m i ≤ q-1 := min_le_left _ _

theorem initial_le (k : Nat) (t : Transcript (User m)) :
    (LeafChoice.blocked k t).card ≤ m+1 := by
  simpa [User] using card_le_univ (LeafChoice.blocked k t)

theorem bounded (hh : 0 < h) (same : Equality m q h)
    (log : Timing.EntryLog t.dag t.log) (hit : Screen.Accept k i.val t)
    (len : t.log.length ≤ q+1) :
    width hh same k i t ≤ quota m i :=
  le_min ((width_le hh).trans ((card_le_card (touched log hit)).trans (Biased.touched_le hit len)))
    ((scored hh same log hit).trans (Nat.add_le_add_right (initial_le k t) _))

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Uncached
