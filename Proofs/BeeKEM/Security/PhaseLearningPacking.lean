module

public import Proofs.BeeKEM.Security.PhaseLearningHeldOut
public import Proofs.BeeKEM.Security.PhaseLearningRecords

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Lottery.Retry (mean mean_const hits misses failed)

variable {α : Type} {m q k t D : Nat}

def Packing (good : Set α) (helps : α → α → Prop) (D : Nat) : Prop :=
  ∀ (n : Nat) (x : Fin n → α) (s : Finset (Fin n)),
    (∀ i ∈ s, x i ∈ good) →
    (∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ helps (x i) (x j)) → s.card ≤ D

variable {good : Set α} {helps : α → α → Prop}

def Any (helps : α → α → Prop) (y : Fin t → α) (x : α) : Prop :=
  ∃ i, helps (y i) x

theorem Packing.limit (pack : Packing good helps D) (t : Nat) :
    Limit good (Any (t := t) helps) D := by
  intro x s miss
  refine pack (t+1) x s (fun i hi ↦ (miss i hi).1) ?_
  intro i _ j hj ne yes
  obtain ⟨l,eq⟩ := Fin.exists_succAbove_eq ne
  exact (miss j hj).2 ⟨l,by simpa only [omitAt,eq] using yes⟩

theorem Packing.labels {β : Type} (code : α → β) (types : Fin D → β)
    (few : ∀ a ∈ good, ∃ j, code a = types j)
    (ok : ∀ a ∈ good, ∀ b ∈ good, code a = code b → helps a b ∨ helps b a) :
    Packing good helps D := by
  intro n x s mem miss
  have exists_id (i : s) := few _ (mem i.val i.property)
  choose tag eq using exists_id
  have inj : Function.Injective tag := by
    intro i j same
    apply Subtype.ext
    by_contra ne
    have together := (eq i).trans ((congrArg types same).trans (eq j).symm)
    exact (ok _ (mem i.val i.property) _ (mem j.val j.property) together).elim
      (miss _ i.property _ j.property ne) (miss _ j.property _ i.property (Ne.symm ne))
  simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective _ inj

def handles (q k : Nat) (x y : Transcript (User m)) : Prop :=
  ValidMask (Common.all m) k y (least q x)

theorem handles_self {x : Transcript (User m)} : handles q k x x ↔ Possible q k x :=
  least_valid

theorem Packing.possible {E : Set (Transcript (User m))}
    (pack : Packing E (handles q k) D) {x} (mem : x ∈ E) :
    Possible q k x := by
  by_contra bad
  have h := pack (D+1) (fun _ ↦ x) Finset.univ (fun _ _ ↦ mem)
    (fun _ _ _ _ _ yes ↦ bad (handles_self.mp yes))
  simp at h

theorem Packing.of_profiles {E : Set (Transcript (User m))}
    (types : Fin D → User m ⊕ Wide.Slot q → Bool)
    (ok : ∀ x ∈ E, Possible q k x ∧ ∃ i, profile q x = types i) :
    Packing E (handles q k) D := by
  refine labels (profile q) types (fun x hx ↦ (ok x hx).2) ?_
  intro x _ y hy same
  left
  rw [handles,same_least same,least_valid]
  exact (ok y hy).1

end Proofs.BeeKEM.Security.Live.Phase.Learning
