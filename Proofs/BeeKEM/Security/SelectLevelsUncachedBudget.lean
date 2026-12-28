module

public import Proofs.BeeKEM.Security.SelectLevelsUncachedWidth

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

open Common.Pack (Labeling)

variable {hh : 0 < h}

theorem blocked (mem : Sum.inl x ∈ flags hh same k i t) :
    x ∈ LeafChoice.blocked k t := by
  obtain ⟨front,y,s,rest,_|j,cut,bad,eq,_⟩ := mem_flags.mp mem
  · obtain rfl := Sum.inl.inj eq
    have leak : Query.compromise y s ∈ t.log :=
      cut.symm ▸ List.mem_append_right _ List.mem_cons_self
    exact mem_filter.mpr ⟨mem_univ _,Bool.eq_false_iff.mpr
      (fun on ↦ bad.2.not_ge (Labeling.permitted_initial.mp on s leak))⟩
  contradiction

theorem prior (mem : Sum.inr j ∈ flags hh same k i t) :
    j ≤ i ∧ ∃ x s, Query.compromise x s ∈ t.log ∧ j.val+1 ∈ s ∧
      Query.update x (j.val+1) ∈ t.log ∧ Scan.issuedAfter t.log s x (j.val+1) < k := by
  obtain ⟨front,x,s,rest,_|a,cut,bad,eq,_⟩ := mem_flags.mp mem
  · contradiction
  obtain rfl := Sum.inr.inj eq
  exact ⟨Profile.through_le (of_decide_eq_true bad.1.1),x,s,
    cut.symm ▸ List.mem_append_right _ List.mem_cons_self,bad.1.2.1,bad.1.2.2,bad.2⟩

theorem strict (log : Timing.EntryLog t.dag t.log) (hit : Screen.Accept k i.val t)
    (mem : Sum.inr j ∈ flags hh same k i t) : j < i := by
  obtain ⟨le,x,s,leak,seen,_,small⟩ := prior mem
  apply lt_of_le_of_ne le
  rintro rfl
  exact small.not_ge ((PrefixClock.seen_later log hit leak seen).trans Scan.later_le)

theorem count {L : Finset (Slot q)}
    (rows : ∀ j, Sum.inr j ∈ flags hh same k i t → j ∈ L) :
    width hh same k i t ≤ (LeafChoice.blocked k t).card + L.card := by
  have sub : flags hh same k i t ⊆
      (LeafChoice.blocked k t).image Sum.inl ∪ L.image Sum.inr := by
    rintro (x|j) mem
    · exact mem_union_left _ (mem_image_of_mem _ (blocked mem))
    exact mem_union_right _ (mem_image_of_mem _ (rows j mem))
  exact (width_le hh).trans ((card_le_card sub).trans
    ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)))

theorem budget (hh : 0 < h) (same : Equality m q h) (k : Nat) (i : Slot q)
    (t : Transcript (User m)) :
    width hh same k i t ≤ (LeafChoice.blocked k t).card + (i.val+1) := by
  rw [← Fin.card_Iic i]
  exact count (fun _ mem ↦ mem_Iic.mpr (prior mem).1)

theorem scored (hh : 0 < h) (same : Equality m q h)
    (log : Timing.EntryLog t.dag t.log) (hit : Screen.Accept k i.val t) :
    width hh same k i t ≤ (LeafChoice.blocked k t).card + i.val := by
  rw [← Fin.card_Iio i]
  exact count (fun _ mem ↦ mem_Iio.mpr (strict log hit mem))

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Uncached
