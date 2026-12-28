module

public import Proofs.BeeKEM.Security.SelectLevelsPartialCoverBack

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

def bits (m q h : Nat) := (m+1) + h*(q+1) + 1

theorem bits_pos (m q h : Nat) : 0 < bits m q h := Nat.succ_pos _

theorem seed_lt (m q h : Nat) : Fintype.card (Seed m q h) < 2^bits m q h := by
  simp only [Seed,Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Slot,User,
    Fintype.card_fin,bits]
  apply lt_of_le_of_lt _ (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self _))
  rw [pow_add 2 (m+1),pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self _)

def Serves (k R : Nat) (i : Slot q) (c : Seed m q h) (t : Transcript (User m)) :=
  CloseTo (Evidence.byLog q h k t) i (touched i t.log) R c

def Needed (hh : 0 < h) (k : Nat) (i : Slot q) (p : Transcript (User m) → Prop)
    (t : Transcript (User m)) :=
  p t ∧ Replay.RealLog q hh k t ∧ Screen.Accept k i.val t ∧
    ¬ (Profile.entire m q).OutsideWallet t.log k ∧ TracePlan.CheckedOld hh k i t

def width (m q h B : Nat) := PartialCover.bound B (bits m q h) (length m q h)

variable {p : Transcript (User m) → Prop} {B : Nat}

theorem individual (need : Needed hh k i p t) (R : Nat) :
    ∃ c : Seed m q h, Serves k R i c t := by
  let E := Evidence.byLog q h k t
  let c : Seed m q h := (E.optimal.initial,fun j ↦
    ⟨E.optimal.keep j,Nat.lt_succ_of_le (E.optimal_le j)⟩)
  have eq : changes c E.optimal (touched i t.log) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro a hit
    apply (mem_filter.mp hit).2
    cases a <;> rfl
  have top := (need.2.1.checked need.2.2.1).mpr need.2.2.2.2
  exact ⟨c,E.optimal,⟨E.optimal_valid,top,E.optimal_le⟩,by rw [eq,card_empty]; exact Nat.zero_le _⟩

def Pack (hh : 0 < h) (k R B : Nat) (i : Slot q) (p : Transcript (User m) → Prop) :=
  PartialCover.Batch (Needed hh k i p) (Serves (h := h) k R i) B (bits m q h)

def Works (F : Fin W → Seed m q h) (hh : 0 < h) (k R : Nat) (i : Slot q)
    (p : Transcript (User m) → Prop) :=
  ∀ t, Needed hh k i p t → Near F k R i t

theorem of_pack (pos : 0 < B) (pack : Pack hh k R B i p) :
    ∃ F : Fin (width m q h B) → Seed m q h, Works F hh k R i p := by
  classical
  let H := fun c : Seed m q h ↦ univ.filter fun D : IndexSet m q h ↦ Accept D c
  let label := fun t : Transcript (User m) ↦
    index (Evidence.byLog q h k t) i (touched i t.log) R
  have eq : ∀ c t, label t ∈ H c ↔ Serves k R i c t := fun _ _ ↦
    mem_filter.trans ((and_iff_right (mem_univ _)).trans accept_iff)
  obtain ⟨F,all⟩ := PartialCover.directory (seed_lt m q h) (count_lt m q h) pos
    (bits_pos m q h) eq (fun _ need ↦ individual need R) pack
  exact ⟨F,fun t need ↦ (RowBox.near_iff _).mpr (all t need)⟩

theorem Works.pack {F : Fin W → Seed m q h} (all : Works F hh k R i p) (pos : 0 < B)
    (le : W ≤ B) : Pack hh k R B i p := by
  have ok : PartialCover.Directory (Needed hh k i p) (Serves (h := h) k R i) W :=
    ⟨F,fun t need ↦ (RowBox.near_iff _).mp (all t need)⟩
  exact ok.batch pos le (bits_pos ..)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Density
