module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPortionWire

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Branching

open Finset

namespace Portions

variable {X V : Type} {A B : Finset X} {D : Finset V} {x y : X} {v w : V}
    {ok : X → V → Prop} {c f : X → Option V} {e n m l : Nat}

namespace Training

variable {J : Type} {π : X → J} {j : J} {t : Fin l → J}

def provides (π : X → J) (A : Finset X) (c : X → Option V) (j : J) (v : V) :=
  ∃ x ∈ A, π x = j ∧ c x = some v

noncomputable def sources (π : X → J) (A : Finset X) (c : X → Option V) (x : X) :
    Finset J := by
  classical
  exact match c x with
  | none => ∅
  | some v => (group c A v).image π

theorem mem_sources :
    j ∈ sources π A c x ↔ ∃ v, c x = some v ∧ provides π A c j v := by
  classical
  cases eq : c x with
  | none => simp [sources,eq]
  | some v =>
    simp only [sources,eq,mem_image,mem_group,Option.some.injEq,provides]
    grind

noncomputable def bucket (π : X → J) (A : Finset X) (j : J) : Finset X := by
  classical
  exact A.filter fun x ↦ π x = j

theorem mem_bucket : x ∈ bucket π A j ↔ x ∈ A ∧ π x = j := by
  classical
  simp only [bucket,mem_filter]

def Load (π : X → J) (A : Finset X) (m : Nat) :=
  ∀ j, (bucket π A j).card ≤ m

theorem Load.project [DecidableEq J] (w : Load π A m) (sub : B ⊆ A) :
    B.card ≤ m*(B.image π).card := by
  classical
  rw [mul_comm]
  refine (card_le_card ?_).trans (card_biUnion_le_card_mul _ (bucket π A) _ (fun j _ ↦ w j))
  intro x h
  exact mem_biUnion.mpr ⟨π x,mem_image_of_mem _ h,mem_bucket.mpr ⟨sub h,rfl⟩⟩

theorem Load.total [Fintype J] (w : Load π A m) :
    A.card ≤ m * Fintype.card J := by
  classical
  exact (w.project (B := A) Subset.rfl).trans
    (Nat.mul_le_mul_left _ (card_le_univ _))

theorem Load.source_count (w : Load π A m) (same : c x = some v) :
    (group c A v).card ≤ m*(sources π A c x).card := by
  classical
  simp only [sources,same]
  exact w.project (fun _ h ↦ (mem_group.mp h).1)

noncomputable def labelsAt (π : X → J) (A : Finset X) (c : X → Option V) (j : J) :
    Finset V := by
  classical
  exact (bucket π A j).biUnion fun x ↦ (c x).toFinset

theorem mem_labelsAt : v ∈ labelsAt π A c j ↔ provides π A c j v := by
  classical
  simp only [labelsAt,mem_biUnion,mem_bucket,Option.mem_toFinset,Option.mem_def,
    provides,and_assoc]

noncomputable def collect (π : X → J) (A : Finset X) (c : X → Option V) (t : Fin l → J) :
    Finset V := by
  classical
  exact univ.biUnion fun i ↦ labelsAt π A c (t i)

theorem mem_collect : v ∈ collect π A c t ↔ ∃ i, provides π A c (t i) v := by
  classical
  simp only [collect,mem_biUnion,mem_univ,mem_labelsAt,true_and]

theorem Load.size (w : Load π A m) (c : X → Option V) (t : Fin l → J) :
    (collect π A c t).card ≤ l*m := by
  classical
  rw [collect]
  refine (card_biUnion_le_card_mul _ _ m ?_).trans_eq (by rw [card_univ,Fintype.card_fin])
  intro i _
  rw [labelsAt]
  refine (card_biUnion_le_card_mul _ _ 1 ?_).trans ?_
  · intro x _
    cases eq : c x <;> simp
  rw [mul_one]
  exact w _

end Training

end Portions

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Branching
