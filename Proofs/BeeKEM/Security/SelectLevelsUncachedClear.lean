module

public import Proofs.BeeKEM.Security.SelectLevelsUncachedFit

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

variable (hh : 0 < h) (same : Equality m q h)

theorem zero_iff :
    width hh same k i t = 0 ↔
      ∀ front x s rest u, t.log = front ++ .compromise x s :: rest →
        clash (Profile.through m h i) t k x s u → Found hh same i front (coord x u) := by
  rw [width,card_eq_zero,image_eq_empty,eq_empty_iff_forall_notMem]
  constructor
  · intro empty front x s rest u cut bad
    exact Classical.byContradiction fun miss ↦
      empty _ (mem_flags.mpr ⟨front,x,s,rest,u,cut,bad,rfl,miss⟩)
  intro all a mem
  obtain ⟨front,x,s,rest,u,cut,bad,rfl,miss⟩ := mem_flags.mp mem
  exact miss (all front x s rest u cut bad)

theorem clear (ok : PrefixClock.Clear k (i.val+1) t.log) :
    width hh same k i t = 0 := by
  apply (zero_iff hh same).mpr
  intro front x s rest u cut bad
  have avoid := (PrefixClock.through_iff (i := i) hh).mpr ok
  have leak : Query.compromise x s ∈ t.log :=
    cut.symm ▸ List.mem_append_right _ List.mem_cons_self
  exact (AncestorCheck.outside_iff.mp avoid x s leak u bad).elim

theorem clear_iff (apart : ∀ front x s rest u, t.log = front ++ .compromise x s :: rest →
    clash (Profile.through m h i) t k x s u → ¬ Found hh same i front (coord x u)) :
    PrefixClock.Clear k (i.val+1) t.log ↔ width hh same k i t = 0 := by
  refine ⟨clear hh same,fun eq ↦ (PrefixClock.through_iff (i := i) hh).mp ?_⟩
  apply (AncestorCheck.outside_iff (t := t)).mpr
  intro x s leak u bad
  obtain ⟨front,rest,cut⟩ := List.append_of_mem leak
  exact apart front x s rest u cut bad ((zero_iff hh same).mp eq front x s rest u cut bad)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Uncached
