module

public import Proofs.BeeKEM.Security.SelectLevelsFoldFixMask

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

namespace Storage

open Agreement
open Phase.Private.Single
open Reserve (Covers Protects skip tip)
open EndFilter (Test)

variable {Ω : Type} {k Q : Nat} {i : Slot q} {p : Instant.Rule (User m)} {F : Test (User m)}
    {t : Transcript (User m)} {x : User m}

variable {j : Slot q} {N R : Nat} {b : User m}

variable {s M : Finset (User m)} {B C : Table m q} {L : Nat}

def pick (B C : Table m q) (M : Finset (User m)) : Table m q :=
  fun x ↦ if x ∈ M then C x else B x

theorem pick_left (no : x ∉ M) : RightAt (pick B C M) k i t x ↔ RightAt B k i t x := by
  simp only [RightAt,pick,ite_eq_right no]

theorem pick_right (yes : x ∈ M) : RightAt (pick B C M) k i t x ↔ RightAt C k i t x := by
  simp only [RightAt,pick,ite_eq_left yes]

theorem pick_iff :
    defects (pick B C M) k i t ⊆ s ↔
      defects B k i t \ s ⊆ M ∧ Disjoint M (defects C k i t \ s) := by
  rw [distance,disjoint_left]
  constructor
  · intro ok
    constructor
    · intro x bad
      obtain ⟨wrong,no⟩ := mem_sdiff.mp bad
      by_contra absent
      exact sound_at.mpr ((pick_left absent).mp (ok x no)) wrong
    intro x yes bad
    obtain ⟨wrong,no⟩ := mem_sdiff.mp bad
    exact sound_at.mpr ((pick_right yes).mp (ok x no)) wrong
  rintro ⟨incl,free⟩ x no
  by_cases yes : x ∈ M
  · exact (pick_right yes).mpr (sound_at.mp fun bad ↦ free yes (mem_sdiff.mpr ⟨bad,no⟩))
  exact (pick_left yes).mpr (sound_at.mp fun bad ↦ yes (incl (mem_sdiff.mpr ⟨bad,no⟩)))

noncomputable def blend (B C : Table m q) (L : Nat) (j : Fin (FilterBook.count m L)) :=
  pick B C (FilterBook.book m L j)

theorem blend_iff :
    (∃ j, (defects (blend B C L j) k i t).card ≤ R) ↔
      ∃ s : Finset (User m), s.card ≤ R ∧
        Separator.Separates (Separator.list m L) (defects B k i t \ s) (defects C k i t \ s) := by
  constructor
  · rintro ⟨j,le⟩
    exact ⟨_,le,FilterBook.book m L j,((Separator.list m L).equivFin.symm j).property,
      pick_iff.mp (Subset.refl _)⟩
  rintro ⟨s,small,M,mem,yes⟩
  obtain ⟨j,rfl⟩ := FilterBook.in_book mem
  exact ⟨j,(card_le_card (pick_iff.mpr yes)).trans small⟩

theorem blend_bound (far : ∀ j, R < (defects (blend B C L j) k i t).card)
    (few : s.card ≤ R) (common : defects B k i t ∩ defects C k i t ⊆ s) :
    L < Separator.fee (defects B k i t \ s) (defects C k i t \ s) := by
  by_contra! cheap
  have free : Disjoint (defects B k i t \ s) (defects C k i t \ s) := by
    refine disjoint_left.mpr fun x b c ↦ ?_
    exact (mem_sdiff.mp b).2 (common (mem_inter.mpr ⟨(mem_sdiff.mp b).1,(mem_sdiff.mp c).1⟩))
  obtain ⟨j,le⟩ := blend_iff.mpr ⟨s,few,Separator.all m L _ _ free cheap⟩
  exact (far j).not_ge le

end Storage

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
