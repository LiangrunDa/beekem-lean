module

public import Proofs.BeeKEM.Security.PhaseLearningColorPalette

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Labeling

open Neighborhood (Coord value)

variable {α : Type} {m q B k d : Nat} {S : Labeling α m q B}

namespace Limits

variable (L : Limits m q) (rule : Site m q → Bool)

def mask : Mask m q :=
  ⟨fun x ↦ rule (L.atSite (.inl x)),fun j ↦ rule (L.atSite (.inr j))⟩

theorem mask_value (c : Coord m q) : value (L.mask rule) c = rule (L.atSite c) := by
  cases c <;> rfl

def Valid : Prop := ValidMask L.use L.k L.trace (L.mask rule)

theorem valid_iff : L.Valid rule ↔ L.Fits rule ∧
    (L.mask rule).Rostered L.trace.dag L.trace.log := by
  constructor
  · intro good
    obtain ⟨leaf,row⟩ := Common.least_minimal good.2.1 good.1
    refine ⟨?_,good.2.1⟩
    rintro (x | i)
    · exact ⟨leaf x,fun on ↦ permitted_initial.mpr fun z leak ↦ (good.2.2 x z leak).1 on⟩
    exact ⟨row i,fun on ↦ permitted_row.mpr fun x z leak ↦ (good.2.2 x z leak).2 i on⟩
  rintro ⟨ok,closed⟩
  refine ⟨fun i target ↦ (ok (.inr i)).1 (Common.least_target target),closed,?_⟩
  intro x z leak
  exact ⟨fun mark ↦ permitted_initial.mp ((ok (.inl x)).2 mark) z leak,
    fun i mark ↦ permitted_row.mp ((ok (.inr i)).2 mark) x z leak⟩

def menu (pos : 0 < d) (label : Fin d → Site m q → Bool) : Common.Menu m q d :=
  ⟨L.mask ∘ label,⟨0,pos⟩⟩

end Limits

def realize (label : Fin B → Site m q → Bool) : Online m q B :=
  ⟨fun i x ↦ label i (.inl x),fun i j xs ↦ label i (.inr (j,xs))⟩

theorem clear_iff_labels :
    S.Clear k ↔ ∃ rule : Fin B → Site m q → Bool,
      ∀ a, (S.limits k a).Valid (rule (S.group a)) := by
  constructor
  · intro h
    let rule (i : Fin B) : Site m q → Bool
      | .inl x => S.smallest.initial i x
      | .inr (j,xs) => S.smallest.read i j xs
    exact ⟨rule,h.covers⟩
  rintro ⟨rule,ok⟩
  exact Labeling.clear_iff.mpr ⟨realize rule,ok⟩

namespace Palette

variable (P : Palette m q d) (L : Limits m q) (pos : 0 < d)

def Direct : Prop := L.Valid (P.label (P.group L))

theorem direct_iff : P.Direct L ↔ P.Fits L ∧
    (L.mask (P.label (P.group L))).Rostered L.trace.dag L.trace.log := L.valid_iff _

theorem direct_covers (good : ∀ a, P.Direct (S.limits k a)) :
    (P.traces S k).Covers (realize P.label) k := good

theorem direct_clear (good : ∀ a, P.Direct (S.limits k a)) :
    (P.traces S k).Clear k := (P.direct_covers good).clear

def lookup (pos : 0 < d) (label : Fin d → Site m q → Bool) : Palette m q d :=
  ⟨fun r ↦ (r.menu pos label).pick r.k r.use r.trace,label⟩

theorem lookup_iff (label : Fin d → Site m q → Bool) :
    (lookup pos label).Direct L ↔ ∃ i, L.Valid (label i) :=
  (Common.fits_iff L.use L.k L.trace _).symm.trans
    ((L.menu pos label).chosen_iff L.k L.use L.trace)

theorem searched : (lookup pos P.label).Direct L ↔ ∃ i, L.Valid (P.label i) :=
  lookup_iff L pos P.label

end Palette

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Labeling
