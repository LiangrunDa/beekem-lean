module

public import Proofs.BeeKEMVariants.D1.Wire.EngineBase

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Wire.Engine

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Controller Stage

def seek (j : ℕ) : List Keyed → Codec.Meter (Option Word × List Keyed)
  | [] => ⟨(none,[]),3⟩
  | r::rs =>
    if r.id < j then
      let s := seek j rs
      ⟨s.val,s.ticks+8⟩
    else if r.id = j then ⟨(some r.pair.1,rs),10⟩
    else ⟨(none,r::rs),10⟩

theorem seek_cost (j : ℕ) (rows : List Keyed) :
    let r := seek j rows
    r.ticks+8*r.val.2.length ≤ 10+8*rows.length := by
  induction rows with
  | nil => exact show 3+8*0 ≤ 10+8*0 by decide
  | cons a t ih =>
    dsimp only at ih ⊢
    rw [seek]
    split_ifs <;> simp only [List.length_cons] <;> omega

variable {n b : ℕ} (C : Local) (z : ℕ) (t : Coins n b)

theorem seek_rows (j : ℕ) (ids : List ℕ) (inc : ids.Pairwise (· < ·)) :
    let s := seek j (ids.map (keyed C z t))
    s.val.1 = (if j ∈ ids then some (Open.pair C z (t.key j)).1 else none) ∧
    ∃ tail : List ℕ, s.val.2 = tail.map (keyed C z t) ∧ tail.Pairwise (· < ·) ∧
      ∀ k > j, k ∈ tail ↔ k ∈ ids := by
  induction ids with
  | nil =>
    refine ⟨?_,[],rfl,by simp,fun _ _ ↦ Iff.rfl⟩
    simp [seek]
  | cons i is ih =>
    obtain ⟨lo,ord⟩ := List.pairwise_cons.mp inc
    dsimp only
    rw [List.map_cons,seek]
    have atId : (keyed C z t i).id = i := rfl
    rw [atId]
    by_cases before : i < j
    · rw [ite_eq_left before]
      obtain ⟨h,tail,eq,strict,mem⟩ := ih ord
      refine ⟨?_,tail,eq,strict,?_⟩
      · simpa only [List.mem_cons,show j ≠ i by omega,false_or] using h
      intro k hk
      rw [List.mem_cons,or_iff_right (show k ≠ i by omega)]
      exact mem k hk
    rw [ite_eq_right before]
    by_cases hit : i = j
    · subst j
      rw [ite_eq_left rfl,ite_eq_left (List.mem_cons_self ..)]
      refine ⟨rfl,is,rfl,ord,?_⟩
      intro k hk
      rw [List.mem_cons,or_iff_right (show k ≠ i by omega)]
    have miss : j ∉ i::is := by
      intro h
      rcases List.mem_cons.mp h with h | h
      · omega
      have := lo _ h
      omega
    rw [ite_eq_right hit,ite_eq_right miss]
    exact ⟨rfl,i::is,rfl,List.pairwise_cons.mpr ⟨lo,ord⟩,fun _ _ ↦ Iff.rfl⟩

def Cursor (d : Finset ℕ) (lo : ℕ) (rows : List Keyed) :=
  ∃ ids : List ℕ, rows = ids.map (keyed C z t) ∧ ids.Pairwise (· < ·) ∧
    ∀ i > lo, i ∈ ids ↔ i ∈ d

theorem initial (d : Finset ℕ) :
    Cursor C z t d 0 ((d.sort (· ≤ ·)).map (keyed C z t)) :=
  ⟨_,rfl,d.sortedLT_sort.pairwise,fun _ _ ↦ Finset.mem_sort _⟩

theorem Cursor.next {d : Finset ℕ} {lo : ℕ} {rows : List Keyed}
    (c : Cursor C z t d lo rows) {j : ℕ} (lt : lo < j) :
    let s := seek j rows
    s.val.1 = (if j ∈ d then some (Open.pair C z (t.key j)).1 else none) ∧
      Cursor C z t d j s.val.2 := by
  obtain ⟨ids,rfl,ord,mem⟩ := c
  obtain ⟨h,tail,eq,ord',keep⟩ := seek_rows C z t j ids ord
  simp only [mem j lt] at h
  exact ⟨h,tail,eq,ord',fun i hi ↦ (keep _ hi).trans (mem _ (lt.trans hi))⟩

end BeeKEMVariants.Dynamic.D1Wire.Engine
