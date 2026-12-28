module

public import Proofs.BeeKEM.Security.PhaseLearningColorDirect
public import Proofs.BeeKEM.Security.PhaseLearningColorSparse

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Labeling

open Neighborhood (Coord value changes distance delta mem_delta size positive)

variable {m q p R : Nat}

namespace Palette

variable (base : Site m q → Bool) (L : Limits m q)

theorem sparse_delta (i : Fin (size m q R)) :
    delta (L.mask base) (L.mask ((sparse R base).label i)) = changes m q R i := by
  ext c
  rw [mem_delta,Limits.mask_value,Limits.mask_value]
  simp only [sparse,Limits.edit,Limits.coor_site,decide_eq_true_eq]
  by_cases e : c ∈ changes m q R i <;> cases base (L.atSite c) <;> simp [e]

theorem sparse_range (M : Mask m q) :
    (∃ i, L.mask ((sparse R base).label i) = M) ↔ distance (L.mask base) M ≤ R := by
  constructor
  · rintro ⟨i,rfl⟩
    rw [distance,sparse_delta]
    exact Neighborhood.card_changes _
  intro close
  obtain ⟨i,code⟩ := Neighborhood.code (delta (L.mask base) M) (R := R) close
  have equal (c : Coord m q) : value (L.mask ((sparse R base).label i)) c = value M c := by
    rw [Limits.mask_value]
    simp only [sparse,Limits.edit,Limits.coor_site,decide_eq_true_eq,code,mem_delta,
      Limits.mask_value]
    cases base (L.atSite c) <;> cases value M c <;> decide
  exact ⟨i,congrArg₂ Mask.mk (funext fun x ↦ equal (.inl x))
    (funext fun j ↦ equal (.inr j))⟩

def radius (R : Nat) (base : Site m q → Bool) : Palette m q (size m q R) :=
  lookup (positive _ _ _) (sparse R base).label

theorem radius_iff :
    (radius R base).Direct L ↔
      ∃ M, ValidMask L.use L.k L.trace M ∧ distance (L.mask base) M ≤ R := by
  rw [radius,lookup_iff]
  constructor
  · rintro ⟨i,ok⟩
    exact ⟨_,ok,(sparse_range base L _).mp ⟨i,rfl⟩⟩
  rintro ⟨M,ok,close⟩
  obtain ⟨i,rfl⟩ := (sparse_range base L _).mpr close
  exact ⟨i,ok⟩

def around (R : Nat) (pos : 0 < p) (bank : Fin p → Site m q → Bool) :
    Palette m q (p * size m q R) :=
  lookup (Nat.mul_pos pos (positive _ _ _)) (near R pos bank).label

theorem around_iff (pos : 0 < p) (bank : Fin p → Site m q → Bool) :
    (around R pos bank).Direct L ↔
      ∃ j M, ValidMask L.use L.k L.trace M ∧ distance (L.mask (bank j)) M ≤ R := by
  rw [around,lookup_iff]
  simp_rw [← radius_iff, radius, lookup_iff]
  constructor
  · rintro ⟨i,ok⟩
    exact ⟨(finProdFinEquiv.symm i).1,(finProdFinEquiv.symm i).2,ok⟩
  rintro ⟨j,i,ok⟩
  refine ⟨finProdFinEquiv (j,i),?_⟩
  simp only [near,join,Equiv.symm_apply_apply,Function.comp_apply]
  exact ok

end Palette

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Labeling
