module

public import Proofs.BeeKEM.Security.SelectLevelsFoldFilterAll
public import Proofs.BeeKEM.Security.SelectLevelsFoldOrdinalTarget
public import Proofs.BeeKEM.Security.SelectLevelsFoldPoliciesAll

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

namespace RunBook

open Online.Adaptive.Ordinal (index index_eq Chart)

variable {W B : Finset Nat} {r d l k R : Nat}

def roof (W : Finset Nat) := W.sup id

theorem below (mem : r ∈ W) : r ≤ roof W := le_sup (f := id) mem

theorem roof_mem (pos : 0 < roof W) : roof W ∈ W := by
  have ne : W.Nonempty := by
    by_contra! empty
    simp [empty,roof] at pos
  simpa [roof] using sup_mem_of_nonempty (f := id) ne

def prev (W : Finset Nat) (r : Nat) := roof (W.filter (· ≤ r))

theorem prev_le : prev W r ≤ r :=
  Finset.sup_le (f := id) fun _ mem ↦ (mem_filter.mp mem).2

theorem prev_mem (pos : 0 < prev W r) : prev W r ∈ W :=
  (mem_filter.mp (roof_mem pos)).1

theorem le_prev (mem : d ∈ W) (le : d ≤ r) : d ≤ prev W r :=
  below (mem_filter.mpr ⟨mem,le⟩)

theorem prev_lt (pos : 0 < r) (absent : r ∉ W) : prev W r < r := by
  refine lt_of_le_of_ne prev_le fun eq ↦ absent ?_
  have yes := prev_mem (W := W) (r := r) (eq.symm ▸ pos)
  rwa [eq] at yes

theorem prev_same (le : d ≤ r) (skip : ∀ u ∈ W, d < u → r < u) :
    prev W r = prev W d := by
  unfold prev
  congr 1
  ext u
  simp only [mem_filter]
  exact and_congr_right fun mem ↦ ⟨fun hi ↦ le_of_not_gt fun low ↦ (skip u mem low).not_ge hi,
    fun low ↦ low.trans le⟩

def inside (W B : Finset Nat) := B.filter fun u ↦ 0 < u ∧ u < roof W

def gaps (W B : Finset Nat) := (inside W B).image (prev W)

def jobs (W B : Finset Nat) :=
  if (gaps W B).Nonempty then gaps W B else B.image (fun _ ↦ 0)

theorem jobs_ne : (jobs W B).Nonempty ↔ B.Nonempty := by
  unfold jobs
  split
  · rename_i ne
    obtain ⟨_,mem⟩ := ne
    obtain ⟨u,hu,_⟩ := mem_image.mp mem
    exact iff_of_true ⟨_,mem⟩ ⟨u,(mem_filter.mp hu).1⟩
  simp

theorem has_job (mem : r ∈ inside W B) : prev W r ∈ jobs W B := by
  have yes : prev W r ∈ gaps W B := mem_image_of_mem _ mem
  rwa [jobs,ite_eq_left (show (gaps W B).Nonempty from ⟨_,yes⟩)]

theorem job_cases (mem : l ∈ jobs W B) :
    (∃ u ∈ inside W B, prev W u = l) ∨ (l = 0 ∧ B.Nonempty) := by
  unfold jobs at mem
  split at mem
  · exact .inl (mem_image.mp mem)
  obtain ⟨u,hu,eq⟩ := mem_image.mp mem
  exact .inr ⟨eq.symm,u,hu⟩

end RunBook

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
