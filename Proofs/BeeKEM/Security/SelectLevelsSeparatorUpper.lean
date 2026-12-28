module

public import Proofs.BeeKEM.Security.SelectLevelsSeparatorProgress

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Separator

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

variable {T A B D : Row m} {p r : Order m} {a b L : Nat}

def fee (A B : Row m) := (A.card+B.card).choose A.card

def width (m L : Nat) := L * length m * (m+2)

def Separates (S : Finset (Row m)) (A B : Row m) :=
  ∃ D ∈ S, A ⊆ D ∧ Disjoint D B

def Universal (S : Finset (Row m)) (L : Nat) :=
  ∀ A B, Disjoint A B → fee A B ≤ L → Separates S A B

theorem of_inter {V : Row m} (free : Disjoint A B) :
    (A ∪ B) ∩ V = A ↔ A ⊆ V ∧ Disjoint V B := by
  constructor
  · intro eq
    refine ⟨eq.symm.subset.trans inter_subset_right,disjoint_left.mpr fun u hu h ↦ ?_⟩
    exact disjoint_left.mp free (eq.subset (mem_inter.mpr ⟨mem_union_right _ h,hu⟩)) h
  rintro ⟨inc,ok⟩
  ext u
  refine ⟨fun h ↦ ?_,fun h ↦ mem_inter.mpr ⟨mem_union_left _ h,inc h⟩⟩
  obtain ⟨un,on⟩ := mem_inter.mp h
  exact (mem_union.mp un).resolve_right (disjoint_left.mp ok on)

theorem upper (m L : Nat) :
    ∃ S : Finset (Row m), S.card ≤ width m L ∧ Universal S L := by
  by_cases pos : 0 < L
  · obtain ⟨C,num,all⟩ := selected m pos
    let cut (p : Order m) := univ.image (fun k : Fin (m+2) ↦ first p k.val)
    refine ⟨C.biUnion cut,(card_biUnion_le_card_mul _ _ (m+2) ?_).trans
      (Nat.mul_le_mul_right _ num),?_⟩
    · exact fun p _ ↦ card_image_le.trans (by simp)
    intro A B free low
    have mem : (A ∪ B,A) ∈ tasks m L := mem_filter.mpr ⟨mem_univ _,subset_union_left,
      by simpa only [card_union_of_disjoint free,fee] using low⟩
    obtain ⟨p,hp,on⟩ := mem_biUnion.mp (all mem)
    obtain ⟨k,eq⟩ := mem_orders.mp (mem_filter.mp on).2
    exact ⟨_,mem_biUnion.mpr ⟨p,hp,mem_image_of_mem _ (mem_univ k)⟩,(of_inter free).mp eq⟩
  exact ⟨∅,Nat.zero_le _,fun A B _ le ↦ (pos ((Nat.choose_pos
    (Nat.le_add_right A.card B.card)).trans_le le)).elim⟩

noncomputable def list (m L : Nat) : Finset (Row m) := (upper m L).choose

theorem size (m L : Nat) : (list m L).card ≤ width m L := (upper m L).choose_spec.1

theorem all (m L : Nat) : Universal (list m L) L := (upper m L).choose_spec.2

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Separator
