module

public import Proofs.BeeKEM.Security.SelectLevelsBarrier

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

namespace Criterion

def Boundary (m h : Nat) (i : Slot q) :=
  {M : Profile m q // (∀ j, M.keep j ≤ h) ∧ M.keep i < h}

namespace Boundary

variable {i : Slot q}

def encode (B : Boundary m h i) : (User m → Bool) × (Slot q → Fin (h+1)) :=
  (B.val.initial,fun j ↦ ⟨B.val.keep j,Nat.lt_succ_of_le (B.property.1 j)⟩)

theorem encode_inj : Function.Injective (encode (m := m) (h := h) (i := i)) := by
  rintro ⟨⟨xs,f⟩,_⟩ ⟨⟨ys,g⟩,_⟩ eq
  obtain ⟨rfl,agree⟩ := Prod.mk.inj eq
  have same : f = g := funext fun j ↦ congrArg Fin.val (congrFun agree j)
  subst g
  rfl

instance : Finite (Boundary m h i) := Finite.of_injective encode encode_inj

theorem exists_boundary (m : Nat) (hh : 0 < h) (i : Slot q) : Nonempty (Boundary m h i) :=
  ⟨⟨⟨fun _ ↦ false,fun _ ↦ 0⟩,fun _ ↦ Nat.zero_le _,hh⟩⟩

abbrev Next (B : Boundary m h i) :=
  {c : Item m i // openAt h i B.val c}

instance (B : Boundary m h i) : Nonempty B.Next :=
  ⟨⟨.inr ⟨i.val,Nat.lt_succ_self _⟩,B.property.2⟩⟩

theorem next_card (B : Boundary m h i) :
    Nat.card B.Next ≤ (m+1)+(i.val+1) := by
  refine (Nat.card_le_card_of_injective (@Subtype.val _ (openAt h i B.val))
    Subtype.val_injective).trans_eq ?_
  rw [Nat.card_eq_fintype_card,items]

theorem min_next (B : Boundary m h i) (w : B.Next → ℝ≥0∞) :
    ∃ c, w c = ⨅ a, w a := by
  classical
  let _ := Fintype.ofFinite B.Next
  obtain ⟨c,_,small⟩ := Finset.exists_min_image Finset.univ w Finset.univ_nonempty
  exact ⟨c,le_antisymm (le_iInf fun a ↦ small a (Finset.mem_univ _)) (iInf_le _ c)⟩

end Boundary

theorem blocked_iff (C : Criterion m q h) (i : Slot q) :
    C.greedy.keep i < h ↔ ∃ B : Boundary m h i, ∀ c : B.Next,
      ¬ C.accepts (extendAt i B.val c.val) := by
  constructor
  · intro low
    exact ⟨⟨_,C.greedy_le,low⟩,fun c ↦ C.greedy_closed i _ c.property⟩
  rintro ⟨B,bad⟩
  exact (C.short_iff i).mpr ⟨_,B.property.2,fun c off ↦ bad ⟨c,off⟩⟩

end Criterion

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
