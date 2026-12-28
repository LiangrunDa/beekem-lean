module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSpanCurrent

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

open Neighborhood (Coord)
open TracePlan

namespace Subview

variable {i j l : Slot q} {t : Transcript (User m)} {hh : 0 < h} {k : Nat}
    {a : Coord m q} {x b : User m} {c e d r w n : Nat}

def Omitted (i : Slot q) (t : Transcript (User m)) (c : Nat) : Prop :=
  let s := t.dag.atEvent (i.val+1)
  ∃ j ∈ s, ∃ u x, Roster.eventAt t.log j = some (.update u) ∧ u ≠ x ∧
    Roster.active t.dag t.log j x = true ∧
    c ∈ s ∧ c < j ∧ joins t c ≠ some u ∧ leaves t c ≠ some u ∧
    changed t s j c ∧ affects t x j c ∧ c ∉ t.dag.past j

noncomputable def omissions (i : Slot q) (t : Transcript (User m)) : Finset Nat := by
  classical
  exact (t.dag.atEvent (i.val+1)).filter (Omitted i t)

theorem mem_omissions : c ∈ omissions i t ↔ Omitted i t c := by
  classical
  rw [omissions,mem_filter]
  refine ⟨And.right,fun yes ↦ ⟨?_,yes⟩⟩
  obtain ⟨_,_,_,_,_,_,_,hc,_⟩ := yes
  exact hc

theorem omissions_sub : omissions i t ⊆ t.dag.atEvent (i.val+1) := by
  classical
  exact filter_subset ..

theorem omissions_mono (seen : j.val+1 ∈ t.dag.atEvent (i.val+1)) :
    omissions j t ⊆ omissions i t := by
  intro c hc
  have sub := t.dag.event_subset (t.dag.event_closed _) seen
  obtain ⟨e,he,u,x,up,ne,active,hc,lt,add,del,ch,aff,no⟩ := mem_omissions.mp hc
  apply mem_omissions.mpr
  refine ⟨e,sub he,u,x,up,ne,active,sub hc,lt,add,del,?_,aff,no⟩
  rcases ch with rem|⟨a,ha,rest⟩
  · exact .inl rem
  exact .inr ⟨a,sub ha,rest⟩

theorem strict (bad : Alert i t (j.val+1) x) : omissions j t ⊂ omissions i t := by
  refine ⟨omissions_mono bad.1,?_⟩
  obtain ⟨hj,u,up,ne,active,c,hc,lt,add,del,ch,aff,no⟩ := bad
  have mem : c ∈ omissions i t :=
    mem_omissions.mpr ⟨_,hj,u,x,up,ne,active,hc,lt,add,del,ch,aff,no⟩
  intro sub
  exact no ((mem_insert.mp (omissions_sub (sub mem))).resolve_left lt.ne)

noncomputable def children (i : Slot q) (t : Transcript (User m)) : Finset (Slot q) := by
  classical
  exact (roster i t).toRight.filter fun j ↦ ∃ x, Alert i t (j.val+1) x

theorem child_iff : j ∈ children i t ↔ Sum.inr j ∈ roster i t ∧ ∃ x, Alert i t (j.val+1) x := by
  classical
  rw [children,mem_filter,mem_toRight]

theorem before (edge : j ∈ children i t) : j.val+1 ∈ t.dag.past (i.val+1) := by
  obtain ⟨_,b,bad⟩ := child_iff.mp edge
  apply (mem_insert.mp bad.1).resolve_left
  intro eq
  rw [eq] at bad
  exact Backtrack.no_self _ _ _ bad

theorem drops (edge : j ∈ children i t) : (omissions j t).card < (omissions i t).card := by
  obtain ⟨_,_,bad⟩ := child_iff.mp edge
  exact card_lt_card (strict bad)

end Subview

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
