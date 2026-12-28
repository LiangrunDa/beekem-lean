module

public import Proofs.BeeKEM.Security.SelectLevelsFoldEditPack

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

namespace RunBook.Repair

variable {W B : Finset Nat} {r d l k R : Nat}
    {Y V D : User m → Finset Nat} {b : User m}

variable {E F : Finset (User m)}

def units (W B : Finset Nat) := max 1 (gaps W B).card

def charge (E : Finset (User m)) (V D : User m → Finset Nat) :=
  ∑ b ∈ E, units (V b) (D b)

theorem no_sentinel (bound : roof W ≤ q+1) :
    gaps W (insert (q+2) B) = gaps W B := by
  unfold gaps inside
  rw [filter_insert,ite_eq_right (by omega : ¬(0 < q+2 ∧ q+2 < roof W))]

theorem jobs_count (bound : roof W ≤ q+1) :
    (jobs W (insert (q+2) B)).card = units W B := by
  rw [jobs,units,no_sentinel bound]
  split
  · rename_i ne
    exact (max_eq_right (card_pos.mpr ne)).symm
  rename_i empty
  rw [not_nonempty_iff_eq_empty.mp empty,card_empty,image_const (insert_nonempty _ _),
    card_singleton,max_eq_left (Nat.zero_le _)]

theorem sum_keys (bound : ∀ b, roof (V b) ≤ q+1) :
    cost (restrictTo E V) (extend q E D) = charge E V D := by
  let f := fun b ↦ (jobs (V b) (insert (q+2) (D b))).image (Prod.mk b)
  have eq : keys (restrictTo E V) (extend q E D) = E.biUnion f := by
    ext ⟨b,l⟩
    simp [key_iff,f]
  have apart : (↑E : Set (User m)).PairwiseDisjoint f := by
    intro b _ c _ ne
    apply disjoint_left.mpr
    intro p one two
    obtain ⟨r,_,rfl⟩ := mem_image.mp one
    obtain ⟨s,_,same⟩ := mem_image.mp two
    exact ne (congrArg Prod.fst same.symm)
  rw [cost,eq,card_biUnion apart,charge]
  refine sum_congr rfl fun b _ ↦ ?_
  unfold f
  rw [card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.snd h),
    jobs_count (bound b)]

theorem bill_eq (bound : ∀ b, roof (V b) ≤ q+1) :
    bill q Y V D = charge (errors Y V D) V D := sum_keys bound

theorem charge_mono (V D : User m → Finset Nat) (sub : E ⊆ F) :
    charge E V D ≤ charge F V D :=
  sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ ↦ Nat.zero_le _)

theorem count_le (E : Finset (User m)) (V D : User m → Finset Nat) :
    E.card ≤ charge E V D := by
  simpa [charge] using
    (sum_le_sum (s := E) (fun b _ ↦ show 1 ≤ units (V b) (D b) from le_max_left _ _))

end RunBook.Repair

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
