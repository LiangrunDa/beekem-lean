module

public import Proofs.BeeKEM.Security.SelectLevelsInterleaveSample

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Interleave

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset Links TracePlan
open Lineage (altitude)
open Replay.Mixed (Seed encode)

variable {a b c : Address m q h} {hh : 0 < h} {k l : Nat} {i j : Slot q}
    {t : Transcript (User m)} {C D : Set (Evidence m q h)} {E : Evidence m q h}
    {M : Profile m q} {p : Names.Region m}

abbrev Label (p : Names.Region m) (α : Type) := ∀ k t, p k t → α

variable {α : Type} {r s : Nat}

def cell (f : Label p α) (x : α) : Names.Region m :=
  fun k t ↦ ∃ hit : p k t, f k t hit = x

theorem cell_sub (f : Label p α) (x : α) : ∀ k t, cell f x k t → p k t :=
  fun _ _ hit ↦ hit.choose

def Coloring (h : Nat) (i : Slot q) (p : Names.Region m) (α : Type) (r : Nat) :=
  ∃ f : Label p α, ∀ x, Tests h i (cell f x) r

theorem directory_iff :
    Names.Directory h i p α ↔ ∃ f : Label p α, ∀ x, Names.Joint h i (cell f x) := by
  constructor
  · rintro ⟨D,all⟩
    choose f good using all
    refine ⟨f,fun x ↦ ⟨D x,?_⟩⟩
    rintro k t ⟨hit,rfl⟩
    exact good k t hit
  rintro ⟨f,yes⟩
  choose D good using yes
  exact ⟨D,fun k t hit ↦ ⟨f k t hit,good _ k t ⟨hit,rfl⟩⟩⟩

theorem coloring_iff (real : Names.Real hh i p) :
    Names.Directory h i p α ↔ Coloring h i p α (amount h i i.val) := by
  rw [directory_iff,Coloring]
  exact exists_congr fun f ↦ forall_congr' fun x ↦ small_batches (SharedRows.real_sub real (cell_sub f x))

theorem adds_iff (real : Names.Real hh i p) {A : Nat}
    (low : ∀ k t, p k t → Replay.Ranked.adds t (i.val+1) ≤ A) :
    Names.Directory h i p α ↔ Coloring h i p α (amount h i A) := by
  rw [directory_iff,Coloring]
  refine exists_congr fun f ↦ forall_congr' fun x ↦
    by_adds (SharedRows.real_sub real (cell_sub f x)) ?_
  exact fun k t hit ↦ low k t (cell_sub f x k t hit)

theorem Tests.mono (big : Tests h i p r) (le : s ≤ r) : Tests h i p s :=
  fun W sub size ↦ big W sub (size.trans le)

theorem logarithmic (real : Names.Real hh i p) :
    Names.Joint h i p ↔ Tests h i p (Nat.clog 2 (i.val+2)+1) := by
  refine ⟨?_,fun all ↦ (small_batches real).mpr (all.mono (by unfold amount bound; omega))⟩
  rintro ⟨x,yes⟩ W sub _
  exact ⟨x,fun w mem ↦ yes w.1 w.2 (sub w mem)⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Interleave
