module

public import Proofs.BeeKEM.Security.PhaseLearningColorBaseline
public import Proofs.BeeKEM.Security.PhaseLearningColorBank
public import Proofs.BeeKEM.Security.LotteryCostDraw

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Labeling

open Lottery.AddressSampler (rank)
open Neighborhood (Coord)

variable {m q d p : Nat}

structure Buckets (m q d : Nat) where
  base : Site m q → Bool
  bit : Site m q → Option (Fin d)

namespace Buckets

variable (D : Buckets m q d) (L : Limits m q)

def marked (i : Fin d) := (coords m q).any fun c ↦
  L.change D.base c && decide (D.bit (L.atSite c) = some i)

theorem marked_iff (i : Fin d) : D.marked L i = true ↔
    ∃ c, L.change D.base c = true ∧ D.bit (L.atSite c) = some i := by
  simp only [marked,List.any_eq_true,mem_coords,true_and,Bool.and_eq_true,decide_eq_true_eq]

def read (bits : Fin d → Bool) (s : Site m q) : Bool :=
  ((D.bit s).map bits).getD false

theorem read_iff (bits : Fin d → Bool) (s : Site m q) :
    D.read bits s = true ↔ ∃ i, D.bit s = some i ∧ bits i = true := by
  unfold read
  cases D.bit s <;> simp

def palette : Palette m q (2 ^ d) where
  group T := rank d (D.marked T)
  label i := Limits.edit D.base (D.read ((rank d).symm i))

def Separated : Prop :=
  ∀ c, L.change D.base c = true → ∃ i, D.bit (L.atSite c) = some i ∧
    ∀ y, D.bit (L.atSite y) = some i → L.keep D.base y = true → False

theorem separated_of_fit {bits : Fin d → Bool}
    (ok : L.Fits (Limits.edit D.base (D.read bits))) : D.Separated L := by
  have h := (L.edit_iff D.base _).mp ok
  intro c atC
  obtain ⟨i,route,yes⟩ := (D.read_iff bits _).mp ((h c).1 atC)
  exact ⟨i,route,fun y same ↦ (h y).2 ((D.read_iff bits _).mpr ⟨i,same,yes⟩)⟩

theorem palette_iff : D.palette.Fits L ↔ D.Separated L := by
  simp only [Palette.Fits,palette,Equiv.symm_apply_apply]
  refine ⟨D.separated_of_fit L,?_⟩
  intro ok
  apply (L.edit_iff D.base _).mpr
  intro c
  constructor
  · intro must
    obtain ⟨i,atI,_⟩ := ok c must
    exact (D.read_iff _ _).mpr ⟨i,atI,(D.marked_iff L i).mpr ⟨c,must,atI⟩⟩
  intro yes
  obtain ⟨i,atI,on⟩ := (D.read_iff _ _).mp yes
  obtain ⟨x,must,e⟩ := (D.marked_iff L i).mp on
  obtain ⟨j,f,none⟩ := ok x must
  obtain rfl := Option.some.inj (f.symm.trans e)
  exact none c atI

theorem optimal :
    D.palette.Fits L ↔ ∃ i, L.Fits (D.palette.label i) := by
  refine ⟨fun ok ↦ ⟨_,ok⟩,?_⟩
  rintro ⟨i,ok⟩
  exact (D.palette_iff L).mpr (D.separated_of_fit L (bits := (rank d).symm i) ok)

theorem separated_of_injective (sound : L.Sound)
    (key : ∀ c, L.change D.base c = true → ∃ i, D.bit (L.atSite c) = some i ∧
      ∀ y, D.bit (L.atSite y) = some i → c = y) : D.Separated L := by
  intro c must
  obtain ⟨i,atI,unique⟩ := key c must
  refine ⟨i,atI,?_⟩
  intro y same
  obtain rfl := unique y same
  exact (L.sound_iff D.base).mp sound c must

def bank (pos : 0 < p) (schemes : Fin p → Buckets m q d) : Palette m q (p * 2 ^ d) :=
  Palette.join pos (palette ∘ schemes)

theorem bank_iff (pos : 0 < p) (schemes : Fin p → Buckets m q d) :
    (bank pos schemes).Fits L ↔ ∃ i, (schemes i).Separated L := by
  simp only [bank,Palette.join_iff,Function.comp_apply,palette_iff]

end Buckets

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Labeling
