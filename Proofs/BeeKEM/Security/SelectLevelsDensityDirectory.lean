module

public import Proofs.BeeKEM.Security.SelectLevelsDensityRules

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Density

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Neighborhood (Coord)
open Replay.Mixed (Seed)
open Replay.Nearby (Near edits pending)
open Cover (touched)
open Levels.Retention (Good)
open RowBox (CloseTo changes)

variable {t : Transcript (User m)} {i j : Slot q} {x : User m} {a : Coord m q}
    {k R W d r b : Nat} {hh : 0 < h} {E : Evidence m q h}
    {M N V : Profile m q} {c : Seed m q h}
variable {T : Finset (Coord m q)} {α : Type} [Fintype α]

def length (m q h : Nat) :=
  let A := Fintype.card (Address m q h)
  let C := Fintype.card (Coord m q)
  (A+A*A) + ((q+1) + (C + (C+1)))

theorem count_lt (m q h : Nat) : Fintype.card (IndexSet m q h) < 2^length m q h := by
  simp only [IndexSet,Rules,length,Fintype.card_prod,Fintype.card_finset,
    Fintype.card_fin,pow_add]
  apply Nat.mul_lt_mul_of_pos_left _ (by positivity)
  exact Nat.mul_lt_mul_of_pos_right (Nat.lt_two_pow_self (n := q+1)) (by positivity)
    |>.trans_le (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left _ (Nat.lt_two_pow_self (n := Fintype.card (Coord m q)+1)).le))

noncomputable def accepted (p : α → Seed m q h) (D : IndexSet m q h) : Finset α := by
  classical
  exact univ.filter fun y ↦ Accept D (p y)

theorem mem_accepted {p : α → Seed m q h} {D : IndexSet m q h} {y : α} :
    y ∈ accepted p D ↔ Accept D (p y) := by
  classical
  exact mem_filter.trans (and_iff_right (mem_univ _))

def Dense (p : α → Seed m q h) (B k R : Nat) (i : Slot q) (t : Transcript (User m)) :=
  Fintype.card α ≤ B * (accepted p
    (index (Evidence.byLog q h k t) i (touched i t.log) R)).card

def Covers (p : α → Seed m q h) (B : Nat) (F : Fin W → Seed m q h) : Prop :=
  ∀ k R i t, Dense p B k R i t → Near F k R i t

theorem exists_directory [Nonempty α] (p : α → Seed m q h) (B : Nat) (pos : 0 < B) :
    ∃ v : Fin (B*length m q h) → α, Covers p B (fun a ↦ p (v a)) := by
  classical
  let β := {D : IndexSet m q h // Fintype.card α ≤ B * (accepted p D).card}
  have few : Fintype.card β < 2^length m q h :=
    (Fintype.card_le_of_injective (Subtype.val : β → IndexSet m q h)
      Subtype.val_injective).trans_lt (count_lt m q h)
  obtain ⟨v,all⟩ := Biased.hit_all (fun b : β ↦ accepted p b.val) (fun b ↦ b.property) pos few
  refine ⟨v,fun k R i t dense ↦ ?_⟩
  obtain ⟨a,mem⟩ := all ⟨_,dense⟩
  exact (RowBox.near_iff _).mpr ⟨a,accept_iff.mp (mem_accepted.mp mem)⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Density
