module

public import Proofs.BeeKEM.Security.SelectLevelsRanked

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay.Ranked

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Cover (touched)
open Neighborhood (Coord)
open Mixed (Seed encode Agrees)
open Nearby (Deck edits different before)

abbrev Word (q h : Nat) := Slot q → Fin (h+1)

def width (R B : Nat) : Nat := 6^R * B^2

def bill (s : Finset (Slot q)) (y : Word q h) := ∏ j ∈ s, max 1 (y j).val

theorem bill_le {s : Finset (Slot q)} {y : Word q h} : bill s y ≤ charge y :=
  prod_le_prod_of_subset_of_one_le (subset_univ _) fun _ _ _ ↦ le_max_left _ _

theorem bill_eq {s : Finset (Slot q)} {y : Word q h} (outside : ∀ j ∉ s, y j = 0) :
    bill s y = charge y :=
  prod_subset (subset_univ _) fun j _ miss ↦ by simp [outside j miss]

variable (s : Finset (Slot q)) {R B : Nat}

def options (h B : Nat) : Finset (Word q h) := by
  classical
  exact univ.filter fun y ↦ charge y ≤ B ∧ ∀ j ∉ s, y j = 0

theorem mem_options {y : Word q h} :
    y ∈ options s h B ↔ charge y ≤ B ∧ ∀ j ∉ s, y j = 0 := by
  classical
  simp only [options,mem_filter,mem_univ,true_and]

theorem possible (h B : Nat) (small : s.card ≤ R) :
    (options s h B).card ≤ width R B := by
  let trim := fun y : Word q h ↦ fun j : s ↦ y j
  have fits (y : Word q h) (hy : y ∈ options s h B) :
      trim y ∈ allowed ↥s h B := by
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    have eq : charge (trim y) = bill s y :=
      prod_coe_sort s (fun j ↦ max 1 (y j).val)
    exact eq.le.trans (bill_le.trans ((mem_options s).mp hy).1)
  have inj : Set.InjOn trim (options s h B) := by
    intro y hy z hz eq
    funext j
    by_cases mem : j ∈ s
    · exact congrFun eq ⟨j,mem⟩
    exact (((mem_options s).mp hy).2 j mem).trans (((mem_options s).mp hz).2 j mem).symm
  refine (card_le_card_of_injOn trim fits inj).trans ((size ↥s h B).trans ?_)
  rw [Fintype.card_coe]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) small)

structure Lists (B : Nat) {L : Nat} (T : Fin L → Word q h) : Prop where
  paid : ∀ a, charge (T a) ≤ B
  all : ∀ y : Word q h, charge y ≤ B → (∀ j ∉ s, y j = 0) → ∃ a, T a = y

theorem listing (h : Nat) (pos : 0 < B) (small : s.card ≤ R) :
    ∃ T : Fin (width R B) → Word q h, Lists s B T := by
  classical
  have le : Fintype.card ↥(options s h B) ≤ Fintype.card (Fin (width R B)) := by
    simpa using possible s h B small
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le le
  let zero : ↥(options s h B) :=
    ⟨fun _ ↦ 0,(mem_options s).mpr ⟨by simpa [charge] using (show 1 ≤ B from pos),fun _ _ ↦ rfl⟩⟩
  let T := Function.extend f id (fun _ ↦ zero)
  refine ⟨fun a ↦ (T a).val,fun a ↦ ((mem_options s).mp (T a).property).1,?_⟩
  intro y paid outside
  let j : ↥(options s h B) := ⟨y,(mem_options s).mpr ⟨paid,outside⟩⟩
  exact ⟨f j,congrArg Subtype.val (f.injective.extend_apply id (fun _ ↦ zero) j)⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay.Ranked
