module

public import Proofs.BeeKEM.Security.SelectLevelsRepair

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

namespace Wallet

open Neighborhood (Coord value distance delta mem_delta inter)
variable {M N : Mask m q} {k : Nat} {i j : Slot q} {t : Transcript (User m)}

def excluded (k : Nat) (i : Slot q) (t : Transcript (User m)) : Finset (Coord m q) :=
  Finset.univ.filter fun a ↦ a ≠ .inr i ∧ value (greatest q k t) a = false

def necessary (i : Slot q) (t : Transcript (User m)) : Finset (Coord m q) :=
  Neighborhood.extra i (rosterLeast t.dag t.log i)

theorem mem_excluded {a : Coord m q} :
    a ∈ excluded k i t ↔ a ≠ .inr i ∧ value (greatest q k t) a = false := by simp [excluded]

theorem mem_necessary {a : Coord m q} :
    a ∈ necessary i t ↔ a ≠ .inr i ∧ value (rosterLeast t.dag t.log i) a = true := by
  simp [necessary,Neighborhood.extra]

theorem separated (free : ¬ Blocked k i t) : Disjoint (excluded k i t) (necessary i t) := by
  have sub := sub_greatest (rosterLeast_rostered t.dag t.log i)
    (not_not.mp (mt blocked_iff.mpr free))
  rw [Finset.disjoint_left]
  intro a l r
  exact Bool.false_ne_true ((mem_excluded.mp l).2.symm.trans (sub.atCoord a (mem_necessary.mp r).2))

variable (s : Schedule m q) (u : Nat)

def edits (k : Nat) (i : Slot q) (t : Transcript (User m)) :=
  ((excluded k i t).filter fun a ↦ s.place a < u) ∪
    ((necessary i t).filter fun b ↦ u ≤ s.place b)

theorem edits_card :
    (edits s u k i t).card = Cut.cost s.place (excluded k i t) (necessary i t) u := by
  apply Finset.card_union_of_disjoint
  exact Finset.disjoint_left.mpr fun _ l r ↦
    (Finset.mem_filter.mp l).2.not_ge (Finset.mem_filter.mp r).2

theorem unavoidable (active : M.row i = true) (on : M.Rostered t.dag t.log)
    (ok : M.OutsideWallet t.log k) : edits s u k i t ⊆ delta (center s u i) M := by
  intro a mem
  rw [mem_delta]
  rcases Finset.mem_union.mp mem with l|r
  · obtain ⟨hx,lt⟩ := Finset.mem_filter.mp l
    obtain ⟨ne,no⟩ := mem_excluded.mp hx
    rw [center_value s u ne,decide_eq_true lt]
    exact fun mark ↦ Bool.false_ne_true (no.symm.trans ((sub_greatest on ok).atCoord a mark.symm))
  obtain ⟨hx,le⟩ := Finset.mem_filter.mp r
  obtain ⟨ne,yes⟩ := mem_necessary.mp hx
  have sub : Neighborhood.Sub (rosterLeast t.dag t.log i) M := rosterLeast_subset on active
  rw [center_value s u ne,decide_eq_false (not_lt.mpr le),sub.atCoord a yes]
  exact Bool.false_ne_true

theorem edits_eq (free : ¬ Blocked k i t) :
    delta (center s u i) (repair s u k i t) = edits s u k i t := by
  refine Finset.Subset.antisymm ?_
    (unavoidable s u (repair_active s u) (repair_rostered s u) (repair_free s u free))
  intro a mem
  rw [mem_delta] at mem
  by_cases eq : a = .inr i
  · subst a
    exact (mem ((center_active s u i).trans (repair_active s u).symm)).elim
  rw [center_value s u eq,repair_value] at mem
  rw [edits,Finset.mem_union]
  by_cases left : s.place a < u
  · refine .inl (Finset.mem_filter.mpr ⟨mem_excluded.mpr ⟨eq, Bool.eq_false_iff.mpr ?_⟩,left⟩)
    intro yes
    exact mem (by simp [left,yes])
  refine .inr (Finset.mem_filter.mpr ⟨mem_necessary.mpr ⟨eq,?_⟩,not_lt.mp left⟩)
  simpa [left] using mem

theorem close_iff (R : Nat) :
    (∃ M : Mask m q, M.row i = true ∧ distance (center s u i) M ≤ R ∧
      M.Rostered t.dag t.log ∧ M.OutsideWallet t.log k) ↔
    ¬ Blocked k i t ∧ Cut.cost s.place (excluded k i t) (necessary i t) u ≤ R := by
  rw [← edits_card]
  constructor
  · rintro ⟨M,active,small,on,ok⟩
    exact ⟨fun h ↦ blocked_iff.mp h (rosterLeast_wallet on active ok),
      (Finset.card_le_card (unavoidable s u active on ok)).trans small⟩
  rintro ⟨free,small⟩
  exact ⟨_,repair_active s u,by rwa [distance,edits_eq s u free],repair_rostered s u,repair_free s u free⟩

end Wallet

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
