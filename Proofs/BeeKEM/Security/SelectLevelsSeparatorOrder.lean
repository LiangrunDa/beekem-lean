module

public import Proofs.BeeKEM.Security.SelectLevelsNamesPlayers

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Separator

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

abbrev Order (m : Nat) := Equiv.Perm (User m)
abbrev Row (m : Nat) := Finset (User m)

variable {T A B D : Row m} {p r : Order m} {a b L : Nat}

def within (T A : Row m) : Finset ↥T := T.attach.filter fun x ↦ x.val ∈ A

theorem mem_within {x : ↥T} : x ∈ within T A ↔ x.val ∈ A := by simp [within]

theorem card_within (sub : A ⊆ T) : (within T A).card = A.card := by
  have image : (within T A).image Subtype.val = A := by
    ext u
    rw [mem_image]
    refine ⟨?_,fun mem ↦ ⟨⟨u,sub mem⟩,mem_within.mpr mem,rfl⟩⟩
    rintro ⟨x,hx,rfl⟩
    exact mem_within.mp hx
  rw [← card_image_of_injective _ Subtype.val_injective,image]

theorem shuffle (left : A ⊆ T) (right : D ⊆ T) (same : A.card = D.card) :
    ∃ σ : Order m, ∀ x ∈ T, σ x ∈ T ∧ (σ x ∈ D ↔ x ∈ A) := by
  obtain ⟨e,eq⟩ := Equiv.Perm.exists_map_finset_eq (within T A) (within T D)
    (by rw [card_within left,card_within right,same])
  obtain ⟨σ,use⟩ := Equiv.Perm.exists_extending_pair (fun x : ↥T ↦ x.val)
    (fun x : ↥T ↦ (e x).val) Subtype.val_injective (Subtype.val_injective.comp e.injective)
  refine ⟨σ,fun x hx ↦ ?_⟩
  let u : ↥T := ⟨x,hx⟩
  have image : σ x = (e u).val := use u
  rw [image]
  refine ⟨(e u).property,?_⟩
  rw [← mem_within (x := e u),← eq,mem_map_equiv,e.symm_apply_apply,mem_within]

def first (p : Order m) (a : Nat) : Row m := univ.filter fun x ↦ (p x).val < a

theorem mem_first {x : User m} : x ∈ first p a ↔ (p x).val < a := by simp [first]

theorem step (p : Order m) (T : Row m) (le : a < m+1) :
    (T ∩ first p (a+1)).card ≤ (T ∩ first p a).card + 1 := by
  have sub : T ∩ first p (a+1) ⊆ insert (p.symm ⟨a,le⟩) (T ∩ first p a) := by
    intro x mem
    obtain ⟨inT,hit⟩ := mem_inter.mp mem
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ (mem_first.mp hit)) with lt|eq
    · exact mem_insert_of_mem (mem_inter.mpr ⟨inT,mem_first.mpr lt⟩)
    exact mem_insert.mpr (.inl (p.eq_symm_apply.mpr (Fin.ext eq)))
  exact (card_le_card sub).trans (card_insert_le ..)

theorem rank (p : Order m) (le : a ≤ T.card) :
    ∃ k : Fin (m+2), (T ∩ first p k.val).card = a := by
  have aux (b : Nat) (small : b ≤ m+1) (hit : a ≤ (T ∩ first p b).card) :
      ∃ k : Fin (m+2), (T ∩ first p k.val).card = a := by
    induction b with
    | zero =>
      exact ⟨0,by simpa [first] using (Nat.eq_zero_of_le_zero
        (show a ≤ 0 from by simpa [first] using hit)).symm⟩
    | succ b ih =>
      by_cases early : a ≤ (T ∩ first p b).card
      · exact ih (by omega) early
      exact ⟨⟨b+1,Nat.lt_succ_of_le small⟩,le_antisymm ((step p T (show b < m+1 from small)).trans
        (Nat.lt_of_not_ge early)) hit⟩
  have all : first p (m+1) = univ := eq_univ_of_forall fun x ↦ mem_first.mpr (p x).isLt
  exact aux (m+1) le_rfl (by rwa [all,inter_univ])

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Separator
