module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPriceAll
public import Proofs.BeeKEM.Security.SelectLevelsPartialCoverBack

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

abbrev BitsAt (N : Nat) := Finset (User N)

abbrev Pattern (N W : Nat) := Fin W → BitsAt N × BitsAt N

variable (f : X → Pattern N W)

def serves (T : BitsAt N) (x : X) :=
  ∃ w, (f x w).1 ⊆ T ∧ Disjoint T (f x w).2

def possible (x : X) := ∃ w, Disjoint (f x w).1 (f x w).2

def shared (K : Finset X) : Prop :=
  ∃ choose : K → Fin W, ∀ x y : K, Disjoint (f x (choose x)).1 (f y (choose y)).2

theorem possible_iff (x : X) : possible f x ↔ ∃ T, serves f T x :=
  ⟨fun ⟨w,ok⟩ ↦ ⟨_,w,Subset.rfl,ok⟩,fun ⟨_,w,sub,ok⟩ ↦ ⟨w,ok.mono_left sub⟩⟩

theorem shared_iff (K : Finset X) :
    shared f K ↔ ∃ T, ∀ x ∈ K, serves f T x := by
  classical
  constructor
  · rintro ⟨g,all⟩
    let A : K → BitsAt N := fun x ↦ (f x (g x)).1
    refine ⟨univ.biUnion A,?_⟩
    intro y hy
    let v : K := ⟨y,hy⟩
    refine ⟨g v,subset_biUnion_of_mem A (mem_univ v),disjoint_left.mpr ?_⟩
    intro b mem bad
    obtain ⟨x,_,yes⟩ := mem_biUnion.mp mem
    exact disjoint_left.mp (all x v) yes bad
  rintro ⟨T,ok⟩
  choose g sub safe using fun x : K ↦ ok x x.property
  exact ⟨g,fun x y ↦ (safe y).mono_left (sub x)⟩

def test (p : X → Prop) (B s : Nat) : Prop :=
  ∀ J : Finset X, (∀ x ∈ J, p x) → J.card = B*s →
    ∃ K ⊆ J, s ≤ K.card ∧ shared f K

theorem test_iff (p : X → Prop) (B s : Nat) :
    test f p B s ↔ PartialCover.Batch p (serves f) B s := by
  constructor
  · intro all J sub count
    obtain ⟨K,inc,num,yes⟩ := all J sub count
    obtain ⟨T,ok⟩ := (shared_iff f K).mp yes
    exact ⟨T,K,inc,num,ok⟩
  intro all J sub count
  obtain ⟨T,K,inc,num,ok⟩ := all J sub count
  exact ⟨K,inc,num,(shared_iff f K).mpr ⟨T,ok⟩⟩

end CommonBits

end Adaptive

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
