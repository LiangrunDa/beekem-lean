module

public import Proofs.BeeKEM.Security.SelectLevelsNamesAll

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.SharedRows

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset TracePlan
open Names (Region Real Joint Directory)
open Neighborhood (Coord value)
open Exposure (revealed)
open Replay.Mixed (Seed encode)

variable {i j : Slot q} {hh : 0 < h} {k l : Nat} {p s : Region m}
    {t r : Transcript (User m)} {M N : Profile m q} {x : Coord m q}

noncomputable def join (hh : 0 < h) (i : Slot q) (p : Region m) : Profile m q := by
  classical
  exact ⟨Names.union hh i p,fun j ↦
    (univ.filter fun y : Fin (h+1) ↦ ∃ k t, p k t ∧ (required hh i t).keep j = y.val).sup
      (fun y ↦ y.val)⟩

theorem init_iff {u : User m} :
    (join hh i p).initial u = true ↔ ∃ k t, p k t ∧ (required hh i t).initial u = true := by
  classical
  simp only [join,Names.union,decide_eq_true_eq]

theorem keep_iff {n : Nat} :
    n < (join hh i p).keep j ↔ ∃ k t, p k t ∧ n < (required hh i t).keep j := by
  classical
  simp only [join,Finset.lt_sup_iff,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨y,⟨k,t,ht,eq⟩,lt⟩
    exact ⟨k,t,ht,eq.symm ▸ lt⟩
  rintro ⟨k,t,ht,lt⟩
  exact ⟨⟨_,Nat.lt_succ_of_le (required_cap hh i t j)⟩,⟨k,t,ht,rfl⟩,lt⟩

theorem cap (hh : 0 < h) (i : Slot q) (p : Region m) (j : Slot q) :
    (join hh i p).keep j ≤ h := by
  by_contra! high
  obtain ⟨_,t,_,lt⟩ := keep_iff.mp high
  exact lt.not_ge (required_cap hh i t j)

theorem le (mem : p k t) : Contains (join hh i p) (required hh i t) :=
  ⟨fun _ yes ↦ init_iff.mpr ⟨k,t,mem,yes⟩,fun _ ↦ le_of_not_gt fun lt ↦
    (lt_irrefl _) (keep_iff.mpr ⟨k,t,mem,lt⟩)⟩

theorem least (all : ∀ k t, p k t → Contains M (required hh i t)) :
    Contains M (join hh i p) := by
  constructor
  · intro u on
    obtain ⟨k,t,mem,yes⟩ := init_iff.mp on
    exact (all k t mem).1 u yes
  intro j
  by_contra! high
  obtain ⟨k,t,mem,lt⟩ := keep_iff.mp high
  exact lt.not_ge ((all k t mem).2 j)

theorem chosen_iff :
    x ∈ chosen (join hh i p) ↔ ∃ k t, p k t ∧ x ∈ chosen (required hh i t) := by
  simp only [mem_chosen]
  cases x with
  | inl => exact init_iff
  | inr j =>
    simp only [value,Profile.leaves,Sum.elim_inr,decide_eq_true_eq]
    exact keep_iff

theorem chosen_sub (sub : Contains M N) : chosen N ⊆ chosen M := by
  intro a on
  rw [mem_chosen] at on ⊢
  cases a with
  | inl x => exact sub.1 x on
  | inr j => exact decide_eq_true ((of_decide_eq_true on : 0 < N.keep j).trans_le (sub.2 j))

theorem free_iff : M.leaves.OutsideWallet t.log k ↔ Disjoint (chosen M) (revealed q k t) := by
  rw [Common.Pack.Labeling.wallet_iff_permitted,disjoint_left]
  simp only [mem_chosen,Exposure.revealed_iff,Bool.not_eq_false]

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.SharedRows
