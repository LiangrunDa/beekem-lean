module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRunStart

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

namespace RunBook

open Online.Adaptive.Ordinal (index index_eq Chart)

variable {W B : Finset Nat} {r d l k R : Nat}

abbrev Atom (m q : Nat) := User m × Bool × Fin (q+2) × Fin (q+2) × Fin (q+2)

namespace Atom

def blocks (a : Atom m q) (r : Nat) : Prop :=
  if r = 0 then a.2.1 = true else
    a.2.2.1.val < r ∨ (a.2.2.2.1.val < r ∧ r ≤ a.2.2.2.2.val)

def blank (m q : Nat) : Atom m q := (0,false,⟨q+1,Nat.lt_succ_self _⟩,0,0)

theorem clear (le : r ≤ q+1) : ¬blocks (blank m q) r := by
  simp [blocks,blank,le.not_gt]
  exact fun ne _ ↦ ne

end Atom

def lastBan (W B : Finset Nat) (l : Nat) :=
  roof ((inside W B).filter fun r ↦ prev W r = l)

theorem last_le : lastBan W B l ≤ roof W :=
  Finset.sup_le (f := id) fun _ hr ↦
    (mem_filter.mp (mem_filter.mp hr).1).2.2.le

theorem job_le (mem : l ∈ jobs W B) : l ≤ roof W := by
  rcases job_cases mem with ⟨u,hu,rfl⟩|⟨rfl,_⟩
  · exact prev_le.trans (mem_filter.mp hu).2.2.le
  exact Nat.zero_le _

theorem skip_last (mem : r ∈ W) (lo : l < r) : lastBan W B l < r := by
  by_contra! hi
  have pos : 0 < lastBan W B l := lt_of_le_of_lt (Nat.zero_le _) lo |>.trans_le hi
  have eq : prev W (lastBan W B l) = l := (mem_filter.mp (roof_mem pos)).2
  exact lo.not_ge (eq ▸ le_prev mem hi)

def record (q : Nat) (b : User m) (W B : Finset Nat) (l : Nat) : Atom m q :=
  (b,decide (0 ∈ B),index q (roof W),index q l,index q (lastBan W B l))

theorem record_iff {b : User m} (bound : roof W ≤ q+1) (job : l ∈ jobs W B) :
    Atom.blocks (record q b W B l) r ↔
      if r = 0 then 0 ∈ B else roof W < r ∨ (l < r ∧ r ≤ lastBan W B l) := by
  simp only [Atom.blocks,record,index_eq bound,index_eq ((job_le job).trans bound),
    index_eq ((last_le (l := l) (B := B)).trans bound),decide_eq_true_eq]

theorem record_free {b : User m} (bound : roof W ≤ q+1) (job : l ∈ jobs W B)
    (ok : Disjoint W B) (mem : r ∈ W) : ¬Atom.blocks (record q b W B l) r := by
  rw [record_iff bound job]
  split
  · rename_i eq
    subst r
    exact disjoint_left.mp ok mem
  exact fun bad ↦ bad.elim (below mem).not_gt fun pair ↦
    (skip_last mem pair.1).not_ge pair.2

theorem record_hit {b : User m} (bound : roof W ≤ q+1) (ok : Disjoint W B)
    (mem : r ∈ B) : ∃ l ∈ jobs W B, Atom.blocks (record q b W B l) r := by
  obtain ⟨l,job⟩ := (jobs_ne (W := W)).mpr ⟨r,mem⟩
  by_cases z : r = 0
  · exact ⟨l,job,by rwa [record_iff bound job,ite_eq_left z,← z]⟩
  have pos := Nat.pos_of_ne_zero z
  by_cases tail : roof W < r
  · exact ⟨l,job,by rw [record_iff bound job,ite_eq_right z]; exact .inl tail⟩
  have absent := disjoint_right.mp ok mem
  have lt : r < roof W := lt_of_le_of_ne (le_of_not_gt tail) fun eq ↦
    absent (eq.symm ▸ roof_mem (eq ▸ pos))
  have yes : r ∈ inside W B := mem_filter.mpr ⟨mem,pos,lt⟩
  refine ⟨_,has_job yes,?_⟩
  rw [record_iff bound (has_job yes),ite_eq_right z]
  exact .inr ⟨prev_lt pos absent,below (mem_filter.mpr ⟨yes,rfl⟩)⟩

end RunBook

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
