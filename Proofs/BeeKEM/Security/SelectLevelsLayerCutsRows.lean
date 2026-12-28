module

public import Proofs.BeeKEM.Security.SelectLevelsLayerCutsPrice

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.LayerCuts

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Replay.Mixed (Seed encode)
open Levels.Retention (level want Good)
open RowBox (roof)
open Cover (touched)
open TracePlan (required)
open Names (mandatory)
open LeafChoice (blocked)

variable {i j : Slot q} {t : Transcript (User m)} {hh : 0 < h}
    {k L B R : Nat} {E : Evidence m q h} {M N : Profile m q}
    {T : Finset (Slot q)} {f : Slot q → Nat} {v : Stack q h} {d : Fin h}
    {A : Finset (User m)}

def levels (v : Stack q h) (j : Slot q) :=
  univ.filter fun d ↦ j ∈ pick (v d)

def highest (v : Stack q h) (j : Slot q) : Nat :=
  (levels v j).sup fun d ↦ d.val + 1

theorem highest_le (v : Stack q h) (j : Slot q) : highest v j ≤ h :=
  Finset.sup_le fun d _ ↦ d.isLt

theorem at_least (yes : j ∈ pick (v d)) : d.val+1 ≤ highest v j :=
  le_sup (f := fun d : Fin h ↦ d.val+1) (mem_filter.mpr ⟨mem_univ _,yes⟩)

theorem highest_mem (eq : highest v j = d.val+1) : j ∈ pick (v d) := by
  by_cases live : (levels v j).Nonempty
  · obtain ⟨l,mem,hi⟩ := sup_mem_of_nonempty (f := fun d : Fin h ↦ d.val+1) live
    have same : l = d := Fin.ext (Nat.succ.inj (hi.trans eq))
    rw [← same]
    exact (mem_filter.mp mem).2
  simp [highest,not_nonempty_iff_eq_empty.mp live] at eq

def lowerRows (T : Finset (Slot q)) (f : Slot q → Nat) : Layers q h :=
  fun d ↦ T.filter fun j ↦ f j = d.val+1

def upperRows (T : Finset (Slot q)) (N : Profile m q) : Layers q h :=
  fun d ↦ T.filter fun j ↦ N.keep j < d.val+1

def inside (M N : Profile m q) (T : Finset (Slot q)) (f : Slot q → Nat) :=
  ∀ j ∈ T, M.keep j ≤ f j ∧ f j ≤ N.keep j

def draws (h : Nat) (T : Finset (Slot q)) (f : Slot q → Nat) (N : Profile m q) :=
  satisfying (lowerRows T f : Layers q h) (upperRows T N)

theorem disjoint (yes : inside M N T f) (d : Fin h) :
    Disjoint (lowerRows T f d) (upperRows T N d) := by
  apply disjoint_left.mpr
  intro j a b
  obtain ⟨mem,eq⟩ := mem_filter.mp a
  exact (mem_filter.mp b).2.not_ge (eq ▸ (yes j mem).2)

theorem produces (valid : inside M N T f) (cap : ∀ j ∈ T, N.keep j ≤ h)
    (ok : v ∈ draws h T f N) : inside M N T (highest v) := by
  intro j mem
  obtain ⟨lo,hi⟩ := valid j mem
  have yes := mem_satisfying.mp ok
  constructor
  · refine lo.trans ?_
    cases eq : f j with
    | zero => exact Nat.zero_le _
    | succ a =>
      have bound : a < h := eq.ge.trans (hi.trans (cap j mem))
      let d : Fin h := ⟨a,bound⟩
      exact at_least (v := v) (d := d) ((yes d).1 (mem_filter.mpr ⟨mem,eq⟩))
  apply Finset.sup_le
  intro d hd
  exact le_of_not_gt fun bad ↦ disjoint_left.mp (yes d).2 (mem_filter.mp hd).2
    (mem_filter.mpr ⟨mem,bad⟩)

theorem own_draw (ok : inside M N T (highest v)) :
    v ∈ draws h T (highest v) N := by
  apply mem_satisfying.mpr
  intro d
  refine ⟨fun j mem ↦ highest_mem (mem_filter.mp mem).2,disjoint_left.mpr ?_⟩
  intro j on off
  obtain ⟨mem,lt⟩ := mem_filter.mp off
  exact lt.not_ge ((at_least on).trans (ok j mem).2)

theorem inside_iff (cap : ∀ j ∈ T, N.keep j ≤ h) :
    inside M N T (highest v) ↔ ∃ f, inside M N T f ∧ v ∈ draws h T f N :=
  ⟨fun ok ↦ ⟨_,ok,own_draw ok⟩,fun ⟨_,valid,yes⟩ ↦ produces valid cap yes⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.LayerCuts
