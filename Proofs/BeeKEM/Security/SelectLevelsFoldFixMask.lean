module

public import Proofs.BeeKEM.Security.SelectLevelsFoldFixAfter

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

variable {s : Finset (User m)} {L : Nat}

noncomputable def mask (m q L : Nat) (a : Fin (FilterBook.count q L)) :=
  flat m (FilterBook.book q L a)

theorem mask_iff :
    (∃ j, (defects (mask m q L j) k i t).card ≤ R) ↔
      ∃ s : Finset (User m), s.card ≤ R ∧
        Separator.Separates (Separator.list q L) (protectAfter s i t) (readAfter s k i t) := by
  constructor
  · rintro ⟨j,le⟩
    exact ⟨_,le,FilterBook.book q L j,((Separator.list q L).equivFin.symm j).property,
      flat_iff.mp (Subset.refl _)⟩
  rintro ⟨s,small,M,mem,yes⟩
  obtain ⟨j,rfl⟩ := FilterBook.in_book mem
  exact ⟨j,(card_le_card (flat_iff.mpr yes)).trans small⟩

theorem after_bound (log : Timing.Actual t.dag t.log) (hit : Screen.Accept k i.val t)
    (far : ∀ j, R < (defects (mask m q L j) k i t).card) (few : s.card ≤ R) :
    L < afterFee s k i t := by
  by_contra! cheap
  have free := (FilterBook.separate (i := i) log hit).mono
    (protect_le (s := s)) (read_le (s := s))
  obtain ⟨j,le⟩ := mask_iff.mpr ⟨s,few,Separator.all q L _ _ free cheap⟩
  exact (far j).not_ge le

theorem after_read (all : payers k i t ⊆ s) : readAfter s k i t = ∅ := by
  apply eq_empty_of_forall_notMem
  intro j mem
  obtain ⟨x,no,yes⟩ := read_mem.mp mem
  exact no (all (payer_iff.mpr ⟨j,yes⟩))

theorem fee_payers : afterFee (payers k i t) k i t = 1 := by
  simp only [afterFee,Separator.fee,after_read (Subset.refl _),card_empty,add_zero,Nat.choose_self]

theorem many_payers (log : Timing.Actual t.dag t.log) (hit : Screen.Accept k i.val t)
    (far : ∀ j, R < (defects (mask m q L j) k i t).card) (pos : 0 < L) :
    R < (payers k i t).card := by
  by_contra! few
  have bad := after_bound log hit far few
  rw [fee_payers] at bad
  exact bad.not_ge pos

end Storage

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
