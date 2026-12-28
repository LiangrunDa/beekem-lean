module

public import Proofs.BeeKEM.Security.SelectLevelsNamesSeparation

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Names

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

variable {f g : Equiv.Perm (User m)} {t r s : Transcript (User m)}
    {c j k k' : Nat} {i a : Slot q} {hh : 0 < h}

variable {α β : Type} [DecidableEq β]

def comparisons (x : α → β) := fun a b ↦ decide (x a = x b)

theorem comparisons_iff [Finite β] {x y : α → β} :
    comparisons x = comparisons y ↔ ∃ e : Equiv.Perm β, ∀ j, e (x j) = y j := by
  constructor
  · intro eq
    have same (a b : α) : x a = x b ↔ y a = y b := by
      apply iff_of_eq
      simpa only [comparisons,decide_eq_true_eq] using
        congrArg (· = true) (congrFun (congrFun eq a) b)
    let pick (b : Set.range x) := b.property.choose
    have found (b : Set.range x) : x (pick b) = b := b.property.choose_spec
    have inj : Function.Injective (fun b : Set.range x ↦ y (pick b)) := by
      intro a b e
      exact Subtype.ext ((found a).symm.trans (((same _ _).mpr e).trans (found b)))
    obtain ⟨e,go⟩ := Equiv.Perm.exists_extending_pair (fun b : Set.range x ↦ b.val)
      _ Subtype.val_injective inj
    refine ⟨e,fun a ↦ ?_⟩
    let b : Set.range x := ⟨x a,a,rfl⟩
    exact (go b).trans ((same (pick b) a).mp (found b))
  rintro ⟨e,all⟩
  funext a b
  simp only [comparisons,← all,e.injective.eq_iff]

def kind {U : Type} : Option (Change U) → Fin 4
  | none => 0
  | some (.add _) => 1
  | some (.remove _) => 2
  | some (.update _) => 3

def person {U : Type} (d : U) : Option (Change U) → U
  | none => d
  | some (.add b) | some (.remove b) | some (.update b) => b

theorem compare_step {x y : Option (Change (User m))} {u v : User m} (base : f u = v) :
    x.map (rename f) = y ↔ kind x = kind y ∧ f (person u x) = person v y := by
  match x, y with
  | none, none => exact iff_of_true rfl ⟨rfl,base⟩
  | none, some z => cases z <;> simp [kind]
  | some a, none => cases a <;> simp [kind]
  | some a, some b =>
    cases a <;> cases b <;> simp [rename,kind,person]

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Names
