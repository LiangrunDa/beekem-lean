module

public import Proofs.BeeKEM.Security.PhaseLearningColorPalette

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Labeling

variable {m q d p : Nat} {L : Limits m q}

namespace Palette

variable (pos : 0 < p) (bank : Fin p → Palette m q d)

def firstFit (L : Limits m q) : Fin p :=
  ((List.finRange p).find? fun i ↦ (bank i).check L).getD ⟨0,pos⟩

theorem firstFit_iff :
    (bank (firstFit pos bank L)).Fits L ↔ ∃ i, (bank i).Fits L := by
  refine ⟨fun ok ↦ ⟨_,ok⟩,?_⟩
  rintro ⟨i,ok⟩
  unfold firstFit
  cases found : (List.finRange p).find? (fun j ↦ (bank j).check L) with
  | none => exact (List.find?_eq_none.mp found i (List.mem_finRange i)
      (((bank i).check_iff L).mpr ok)).elim
  | some j => exact ((bank j).check_iff L).mp (List.find?_some (p := fun r ↦ (bank r).check L) found)

def join : Palette m q (p*d) where
  group L := let i := firstFit pos bank L
             finProdFinEquiv (i,(bank i).group L)
  label a := let r := finProdFinEquiv.symm a
             (bank r.1).label r.2

theorem join_iff : (join pos bank).Fits L ↔ ∃ i, (bank i).Fits L := by
  simp only [Fits,join,Equiv.symm_apply_apply]
  exact firstFit_iff pos bank

def fixed (rule : Site m q → Bool) : Palette m q 1 :=
  ⟨fun _ ↦ 0,fun _ ↦ rule⟩

def scan (rule : Fin p → Site m q → Bool) : Palette m q p where
  group := firstFit pos (fixed ∘ rule)
  label := rule

theorem scan_iff (rule : Fin p → Site m q → Bool) :
    (scan pos rule).Fits L ↔ ∃ i, L.Fits (rule i) :=
  firstFit_iff pos (fixed ∘ rule)

end Palette

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Labeling
