module

public import Proofs.BeeKEM.Security.SelectLevelsGreedy

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

namespace Criterion

open Evidence

variable {i : Slot q} {M : Profile m q} {E : Evidence m q h}

abbrev Item (m : Nat) (i : Slot q) := User m ⊕ Fin (i.val+1)

theorem items (m : Nat) (i : Slot q) :
    Fintype.card (Item m i) = (m+1)+(i.val+1) := by
  simp only [Item,User,Fintype.card_sum,Fintype.card_fin]

def test (i : Slot q) (M : Profile m q) : Item m i → Evidence m q h → Prop
  | .inl x => fun E ↦ M.initial x = true → E.initial x = true
  | .inr j => fun E ↦ E.Allows (Fin.castLE i.isLt j) M (M.keep (Fin.castLE i.isLt j))

theorem test_of_valid (ok : E.Valid M) (i : Slot q) (c : Item m i) : test i M c E := by
  cases c with
  | inl x => exact ok.1 x
  | inr j => exact ok.2 _

variable {C : Criterion m q h}

theorem Fits.tests (fit : C.Fits M) (i : Slot q) (c : Item m i) :
    C.accepts (test i M c) := by
  cases c with
  | inl x =>
    by_cases hit : M.initial x = true
    · exact C.mono (fun _ yes _ ↦ yes) (fit.1 x hit)
    · exact C.yes _ fun _ mark ↦ (hit mark).elim
  | inr j => exact fit.2 _

theorem fits_trim (ok : ∀ c, C.accepts (test i M c)) :
    C.Fits (Evidence.trim h i M) := by
  refine ⟨fun x yes ↦ C.mono (fun _ good ↦ good yes) (ok (.inl x)),fun j ↦ ?_⟩
  simp only [Evidence.trim]
  split
  · rename_i le
    have yes : C.accepts (fun E ↦ E.Allows j M (M.keep j)) :=
      ok (.inr ⟨j.val,Nat.lt_succ_of_le le⟩)
    refine C.mono (fun _ good ↦ ?_) yes
    refine good.mono (min_le_left _ _) (n := j.val) ⟨fun _ ↦ id,?_⟩ le_rfl
    intro a lt
    exact le_of_eq (ite_eq_left ((show a < j from lt).le.trans le)).symm
  · exact C.yes _ fun _ ↦
      ⟨fun p ↦ (Nat.lt_irrefl _ p).elim,fun _ _ _ p ↦ (Nat.not_lt_zero _ p).elim⟩

theorem Fits.trim (fit : C.Fits M) (i : Slot q) :
    C.Fits (Evidence.trim h i M) :=
  fits_trim (fit.tests i)

theorem trim_of_tests (ok : ∀ c, test i M c E) : E.Valid (Evidence.trim h i M) := by
  let point : Criterion m q h :=
    ⟨fun p ↦ p E, fun _ yes ↦ yes E, fun imp ↦ imp E⟩
  exact fits_trim (C := point) (i := i) (M := M) ok

end Criterion

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
