module

public import Proofs.BeeKEM.Security.SelectLevelsHoldoutFit

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Holdout

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Replay.Mixed (Seed encode)
open TracePlan (Contains)
open Evidence (Stronger gather)
open Interleave (advice encode_eq)

variable {Ω I X : Type} {v : Bool → Ω → X} {p : X → Prop} {k r N L : Nat}

open Empirical (either measurable_either)
variable {J H : Type} [Fintype J] [Fintype H] [Fintype I]
    {hit : I → X → Prop} {decode : Finset I → I}

def allSeen (v : Bool → Ω → X) (n : Nat) (p : X → Prop) (J : Type) : Set (J → Ω) :=
  Set.univ.pi fun _ ↦ either v n p

def train (v : Bool → Ω → X) (n : Nat) (p : X → Prop) (hit : I → X → Prop)
    (b : J → Bool) (A : Finset I) : Set (J → Ω) :=
  allSeen v n p J ∩ {x | fit hit (fun j ↦ v (b j) (x j)) = A}

variable [MeasurableSpace Ω] (meas : ∀ b (p : X → Prop), MeasurableSet {w | p (v b w)})

include meas in
theorem meas_all (n : Nat) (p : X → Prop) (J : Type) [Fintype J] :
    MeasurableSet (allSeen v n p J) :=
  MeasurableSet.pi (Set.to_countable _) (fun _ _ ↦ measurable_either meas n p)

include meas in
theorem meas_fit (hit : I → X → Prop) (b : J → Bool) (A : Finset I) :
    MeasurableSet {x : J → Ω | fit hit (fun j ↦ v (b j) (x j)) = A} := by
  classical
  let S := fun i ↦ Set.univ.pi (fun j ↦ {w | hit i (v (b j) w)})
  have good (i : I) : MeasurableSet (S i) :=
    MeasurableSet.pi (Set.to_countable _) (fun j _ ↦ meas (b j) (hit i))
  have eq : {x : J → Ω | fit hit (fun j ↦ v (b j) (x j)) = A} =
      ⋂ i : I, if i ∈ A then S i else (S i)ᶜ := by
    ext x
    simp only [Set.mem_ofPred_eq,Finset.ext_iff,mem_fit,Set.mem_iInter]
    refine forall_congr' fun i ↦ ?_
    by_cases mem : i ∈ A <;> simp [mem,S,Set.mem_pi]
  rw [eq]
  apply MeasurableSet.iInter
  intro i
  split
  · exact good i
  exact (good i).compl

include meas in
theorem meas_train (n : Nat) (p : X → Prop) (hit : I → X → Prop) (b : J → Bool)
    (A : Finset I) : MeasurableSet (train v n p hit b A) :=
  (meas_all meas n p J).inter (meas_fit meas hit b A)

omit [MeasurableSpace Ω] [Fintype J] in
theorem partition (v : Bool → Ω → X) (n : Nat) (p : X → Prop) (hit : I → X → Prop)
    (b : J → Bool) :
    (⋃ A, train v n p hit b A) = allSeen v n p J := by
  ext x
  simp only [train,Set.mem_iUnion,Set.mem_inter_iff,Set.mem_ofPred_eq]
  exact ⟨fun yes ↦ yes.choose_spec.1,fun yes ↦ ⟨_,yes,rfl⟩⟩

omit [MeasurableSpace Ω] [Fintype J] in
theorem disjoint (v : Bool → Ω → X) (n : Nat) (p : X → Prop) (hit : I → X → Prop)
    (b : J → Bool) : Pairwise (Function.onFun Disjoint (train v n p hit b)) := by
  intro A B ne
  exact Set.disjoint_left.mpr fun _ left right ↦ ne (left.2.symm.trans right.2)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Holdout
