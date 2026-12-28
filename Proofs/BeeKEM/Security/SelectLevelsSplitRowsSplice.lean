module

public import Proofs.BeeKEM.Security.SelectLevelsActivityAll

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.SplitRows

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Neighborhood (Coord)
open Cover (touched)
open Replay.Mixed (Seed encode)
open LeafChoice (blocked)
open TracePlan (required)
open Names (mandatory mask)
open Intervals (bias bill sample mix)
open RowBox (roof)
open Density (Dense)
open Levels.Retention (want level Good)

variable {i j : Slot q} {hh : 0 < h} {k B L r : Nat} {t : Transcript (User m)}
    {A : Finset (User m)} {w : Intervals.Weight} {c : Seed m q h}
    {α : Type} [Fintype α]

def positions (i : Slot q) (t : Transcript (User m)) : Finset (Coord m q) :=
  (touched i t.log).toRight.map .inr

theorem mem_positions : Sum.inr j ∈ positions i t ↔ Sum.inr j ∈ touched i t.log := by
  simp [positions]

theorem right (i : Slot q) (t : Transcript (User m)) :
    (positions i t).toRight = (touched i t.log).toRight := by
  ext a
  rw [mem_toRight,mem_positions,mem_toRight]

def splice (A : Finset (User m)) (c : Seed m q h) : Seed m q h := (mask A,c.2)

variable {M : Profile m q}

def InRange (E : Evidence m q h) (M : Profile m q) (A : Finset (User m)) :=
  (∀ b, M.initial b = true → mask A b = true) ∧ ∀ b, mask A b = true → E.initial b = true

theorem left_range (fits : InRange (Evidence.byLog q h k t) M A) (c : Seed m q h) (b : User m) :
    level M (.inl b) ≤ want (splice A c) (.inl b) ∧
    want (splice A c) (.inl b) ≤ level (roof (Evidence.byLog q h k t)
      M) (.inl b) := by
  have lo := fits.1 b
  have hi : mask A b = true → (Evidence.byLog q h k t).initial b = true := fits.2 b
  change (M.initial b).toNat ≤ (mask A b).toNat ∧
    (mask A b).toNat ≤ ((Evidence.byLog q h k t).initial b).toNat
  cases eq : mask A b
  · have no : M.initial b = false :=
      Bool.eq_false_iff.mpr fun yes ↦ Bool.noConfusion ((lo yes).symm.trans eq)
    simp [no]
  rw [hi eq]
  cases M.initial b <;> decide

theorem dense [Nonempty α] (F : α → Seed m q h)
    (good : Good (Evidence.byLog q h k t) i M)
    (fits : InRange (Evidence.byLog q h k t) M A)
    (paid : Intervals.Paid F M (roof (Evidence.byLog q h k t)
      M) (positions i t) B) :
    Dense (fun u ↦ splice A (sample F u)) B k 0 i t := by
  apply (Intervals.density_iff.mpr paid).trans
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro u mem
  apply Density.mem_accepted.mpr
  apply Density.accept_iff.mpr
  refine RowBox.close_iff.mpr ⟨_,good,?_⟩
  rw [Nat.le_zero,card_eq_zero]
  apply eq_empty_of_forall_notMem
  rintro (b|j) bad
  · have le := left_range fits (sample F u) b
    exact (mem_filter.mp bad).2.elim le.1.not_gt le.2.not_gt
  obtain ⟨seen,out⟩ := mem_filter.mp bad
  have le := Intervals.mem_draws.mp mem (.inr j) (mem_positions.mpr seen)
  exact out.elim le.1.not_gt le.2.not_gt

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.SplitRows
