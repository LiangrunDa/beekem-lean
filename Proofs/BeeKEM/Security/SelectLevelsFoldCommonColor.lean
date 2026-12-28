module

public import Proofs.BeeKEM.Security.SelectLevelsFoldOrdinalCriterion

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable {F : Mask m q} {i j : Slot q} {t : Transcript (User m)} {hh : 0 < h}

namespace Adaptive

open Finset
open Neighborhood (Coord)
open Cost (Tick ViewBound)

variable {a k N L : Nat}

namespace CommonBits

variable {X : Type} {W B : Nat}

open PartialCover (Directory)

variable {f : X → Pattern N W} {p : X → Prop}

def Coloring (f : X → Pattern N W) (p : X → Prop) (L : Nat) : Prop :=
  ∃ color : Subtype p → Fin L, ∃ rule : Subtype p → Fin W, ∀ x y : Subtype p,
    color x = color y → Disjoint (f x (rule x)).1 (f y (rule y)).2

theorem coloring_iff : Coloring f p L ↔ Directory p (serves f) L := by
  classical
  constructor
  · rintro ⟨color,rule,free⟩
    let bits := fun i ↦ univ.filter fun u : User N ↦
      ∃ x : Subtype p, color x = i ∧ u ∈ (f x (rule x)).1
    refine ⟨bits,?_⟩
    intro x yes
    let a : Subtype p := ⟨x,yes⟩
    refine ⟨color a,rule a,fun u hu ↦ mem_filter.mpr ⟨mem_univ _,a,rfl,hu⟩,?_⟩
    apply disjoint_left.mpr
    intro u hu bad
    obtain ⟨b,eq,mem⟩ := (mem_filter.mp hu).2
    exact disjoint_left.mp (free b a eq) mem bad
  rintro ⟨T,valid⟩
  choose color win using fun x : Subtype p ↦ valid x x.property
  choose rule sub off using win
  refine ⟨color,rule,fun x y eq ↦ (off y).mono_left ?_⟩
  rw [← eq]
  exact sub x

theorem finite_test :
    Directory p (serves f) L ↔ ∀ J : Finset X, (∀ x ∈ J, p x) →
      Directory (· ∈ J) (serves f) L := by
  classical
  constructor
  · rintro ⟨T,all⟩ J sub
    exact ⟨T,fun x mem ↦ all x (sub x mem)⟩
  intro all
  let D := univ.filter fun u ↦ ∃ x, p x ∧ f x = u
  choose g yes eq using fun u : D ↦ (mem_filter.mp u.property).2
  let J := univ.image g
  have sub : ∀ x ∈ J, p x := by
    intro x mem
    obtain ⟨u,_,rfl⟩ := mem_image.mp mem
    exact yes u
  obtain ⟨T,ok⟩ := all J sub
  refine ⟨T,?_⟩
  intro x px
  let u : D := ⟨f x,mem_filter.mpr ⟨mem_univ _,x,px,rfl⟩⟩
  obtain ⟨i,hit⟩ := ok (g u) (mem_image_of_mem _ (mem_univ _))
  refine ⟨i,?_⟩
  unfold serves at hit
  rw [eq u] at hit
  exact hit

end CommonBits

end Adaptive

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
