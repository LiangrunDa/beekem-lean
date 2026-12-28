module

public import Proofs.BeeKEM.Security.SelectLevelsRadii

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

namespace Links

variable {E : Evidence m q h} {M : Profile m q} {C : Criterion m q h}
    {a b : Address m q h} {i : Slot q} {s : Finset (Address m q h)}

def trapped (X : Finset (Address m q h)) (a : Address m q h) (E : Evidence m q h) : Prop :=
  ¬ permit E a ∨ ∃ s, demand E a s ∧ ∀ b ∈ s, prior a b → b ∈ X

variable {X Y : Finset (Address m q h)}

theorem trapped.mono (bad : trapped X a E) (le : X ⊆ Y) : trapped Y a E := by
  rcases bad with no|⟨s,want,all⟩
  · exact .inl no
  exact .inr ⟨s,want,fun b mem lt ↦ le (all b mem lt)⟩

theorem trapped.congr (eq : ∀ b, prior a b → (b ∈ X ↔ b ∈ Y)) :
    trapped X a E ↔ trapped Y a E := by
  refine or_congr_right <| exists_congr fun s ↦ and_congr_right fun _ ↦ ?_
  exact ⟨fun all b mem lt ↦ (eq b lt).mp (all b mem lt),
    fun all b mem lt ↦ (eq b lt).mpr (all b mem lt)⟩

def missing (M : Profile m q) : Finset (Address m q h) :=
  Finset.univ.filter fun a ↦ M.mark a ≠ true

theorem missing_iff : a ∈ missing M ↔ M.mark a ≠ true := by
  simp only [missing,Finset.mem_filter,Finset.mem_univ,true_and]

theorem trapped_missing :
    trapped (missing M) a E ↔ ¬ localTest M a E := by
  rw [test_iff,not_and_or]
  simp only [trapped,missing_iff,not_forall,not_exists,not_and,exists_prop]

noncomputable def peel (C : Criterion m q h) (X : Finset (Address m q h)) :
    Finset (Address m q h) := by
  classical
  exact Finset.univ.filter fun a ↦ High C (trapped X a)

theorem mem_peel : a ∈ peel C X ↔ High C (trapped X a) := by
  classical
  simp only [peel,Finset.mem_filter,Finset.mem_univ,true_and]

theorem peel_mono (C : Criterion m q h) (le : X ⊆ Y) : peel C X ⊆ peel C Y :=
  fun _ mem ↦ mem_peel.mpr ((mem_peel.mp mem).mono fun _ bad ↦ bad.mono le)

theorem fixed_missing (C : Criterion m q h) :
    peel C (missing C.greedy) = missing C.greedy := by
  ext a
  rw [mem_peel,missing_iff,ne_eq,greedy_mark]
  simp only [High,trapped_missing,not_not]

theorem subset_missing (post : X ⊆ peel C X) : X ⊆ missing C.greedy := by
  intro a
  induction a using (measure (@rank m q h)).wf.induction with
  | h a ih =>
    intro mem
    rw [← fixed_missing,mem_peel]
    refine (mem_peel.mp (post mem)).mono ?_
    rintro E (no|⟨s,want,all⟩)
    · exact .inl no
    exact .inr ⟨s,want,fun b inside lt ↦ ih b lt (all b inside lt)⟩

theorem unmarked_iff :
    C.greedy.mark a ≠ true ↔ ∃ X, a ∈ X ∧ X ⊆ peel C X :=
  ⟨fun no ↦ ⟨missing C.greedy,missing_iff.mpr no,(fixed_missing C).symm.subset⟩,
    fun ⟨_,mem,post⟩ ↦ missing_iff.mp (subset_missing post mem)⟩

end Links

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
