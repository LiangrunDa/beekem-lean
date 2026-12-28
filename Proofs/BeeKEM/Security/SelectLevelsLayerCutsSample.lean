module

public import Proofs.BeeKEM.Security.SelectLevelsLayerCutsMarker

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.LayerCuts

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Separator (Order orders fee)

variable {A B : Separator.Row m} {x y : User m} {p : Order m}

abbrev Sample (m : Nat) := Fin 3 × Order (m+1)

def pick (u : Sample m) : Separator.Row m :=
  if u.1 = 0 then ∅ else if u.1 = 1 then univ else cut u.2

def hits (A B : Separator.Row m) : Finset (Sample m) :=
  univ.filter fun u ↦ A ⊆ pick u ∧ Disjoint (pick u) B

theorem mem_hits {u : Sample m} :
    u ∈ hits A B ↔ A ⊆ pick u ∧ Disjoint (pick u) B := by simp [hits]

theorem fee_pos (A B : Separator.Row m) : 0 < fee A B :=
  Nat.choose_pos (Nat.le_add_right ..)

theorem left_le (live : B.Nonempty) : A.card + 1 ≤ fee A B := by
  have le := card_pos.mpr live
  rw [fee]
  have eq : (A.card + 1).choose A.card = A.card + 1 := by
    rw [Nat.choose_symm_add,Nat.choose_one_right]
  exact eq.ge.trans (Nat.choose_le_choose _ (Nat.add_le_add_left le _))

theorem right_le (live : A.Nonempty) : B.card + 1 ≤ fee A B := by
  have le := left_le (A := B) live
  rwa [fee,Nat.choose_symm_add,Nat.add_comm B.card A.card] at le

theorem empty_side (yes : A = ∅ ∨ B = ∅) :
    Fintype.card (Order (m+1)) ≤ (hits A B).card := by
  rcases yes with rfl|rfl
  · rw [← card_univ]
    refine card_le_card_of_injOn (fun p ↦ (0,p)) (fun p _ ↦ mem_hits.mpr ?_)
      (fun _ _ _ _ eq ↦ (Prod.mk.inj eq).2)
    simp [pick]
  rw [← card_univ]
  refine card_le_card_of_injOn (fun p ↦ (1,p)) (fun p _ ↦ mem_hits.mpr ?_)
    (fun _ _ _ _ eq ↦ (Prod.mk.inj eq).2)
  simp [pick]

theorem both_sides (left : A.Nonempty) (right : B.Nonempty) :
    hits A B = (cuts A B).image (fun p ↦ (2,p)) := by
  ext ⟨i,p⟩
  rw [mem_hits,mem_image]
  fin_cases i
  · have : A ≠ ∅ := ne_empty_iff_nonempty.mpr left
    simp [pick,this]
  · obtain ⟨b,hb⟩ := right
    simp [pick]
    exact fun no ↦ disjoint_left.mp no (mem_univ _) hb
  simp [pick,mem_cuts]

theorem mixed_count (free : Disjoint A B) (left : A.Nonempty) (right : B.Nonempty) :
    3 * ((A.card+B.card+1) * fee A B) * (hits A B).card = Fintype.card (Sample m) := by
  rw [both_sides left right,card_image_of_injective _ (fun _ _ eq ↦ (Prod.mk.inj eq).2),
    mul_assoc,cuts_count free,Fintype.card_prod,Fintype.card_fin]

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.LayerCuts
