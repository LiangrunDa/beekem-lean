module

public import Proofs.BeeKEM.Security.SelectLevelsInterleaveNet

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

variable {G : Net m q h}

theorem followed (ok : Good C) (all : ∀ E ∈ C, E.Valid M)
    (start : M.mark a = true) (path : (unionGraph C).Reach a b) : M.mark b = true := by
  induction path with
  | refl => exact start
  | tail _ link ih =>
    obtain ⟨E,mem,yes⟩ := link
    exact forced ((ok E mem).1 _ _ yes) (test_of_mark (all E mem) ih)

theorem least (ok : Good C) (all : ∀ E ∈ C, E.Valid M) (start : M.mark a = true) :
    Contains M ((unionGraph C).table a) :=
  contains_of_marks fun _ mem ↦ followed ok all start (Net.mem.mp mem)

theorem open_of_valid (ok : Good C) (all : ∀ E ∈ C, E.Valid M) (start : M.mark a = true) :
    (unionGraph C).Open a := by
  rintro b path ⟨E,mem,bad⟩
  exact stop_blocks bad (test_of_mark (all E mem) (followed ok all start path))

theorem open_iff (ok : Good C) :
    (unionGraph C).Open a ↔ ∃ M : Profile m q, M.mark a = true ∧ ∀ E ∈ C, E.Valid M :=
  ⟨fun yes ↦ ⟨_,Net.on .refl,fun _ mem ↦ Net.valid yes (covers mem)⟩,
    fun ⟨_,on,all⟩ ↦ open_of_valid ok all on⟩

theorem joint_iff (hh : 0 < h) (ok : Good C) :
    Evidence.Joint C i ↔ (unionGraph C).Open (Links.root hh i) := by
  rw [open_iff ok,Evidence.Joint]
  exact exists_congr fun _ ↦ and_congr_left' (root_mark hh).symm

theorem permits_iff (ok : Good C) :
    (unionGraph C).Open a ↔ ∀ b, (unionGraph C).Reach a b → ∀ E ∈ C, permit E b := by
  constructor
  · intro yes b path E mem
    by_contra no
    exact yes b path ⟨E,mem,.inl no⟩
  rintro all b path ⟨E,mem,bad⟩
  exact (ok E mem).2.2 _ bad (all b path E mem)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Interleave
