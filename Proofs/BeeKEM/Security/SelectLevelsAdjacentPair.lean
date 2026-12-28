module

public import Proofs.BeeKEM.Security.SelectLevelsAdjacent

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Adjacent

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Neighborhood (Coord)
open Replay.Mixed (Seed)
open Replay.Nearby (Near pending)
open TracePlan (required)
open Cover (touched)
open Levels.Retention (Graded forced level want)
open Strata (above below debt)
open Exposure (fee)

variable {t : Transcript (User m)} {i j : Slot q} {x : User m} {c u : Coord m q}
    {k R W d r b : Nat} {hh : 0 < h} {A B : Seed m q h}

variable {F : CoveringArray.Table (Coord m q) W}

def splice (A B : Seed m q h) (f : Coord m q → Bool) : Seed m q h :=
  (fun x ↦ if f (.inl x) then B.1 x else A.1 x,
    fun j ↦ if f (.inr j) then B.2 j else A.2 j)

def Compatible (A B : Seed m q h) := ∀ f, Graded (splice A B f)

theorem Compatible.symm (ok : Compatible A B) : Compatible B A := by
  intro f
  have eq : splice B A f = splice A B (fun c ↦ !f c) := by
    apply Prod.ext
    · funext x
      cases e : f (.inl x) <;> simp [splice,e]
    funext j
    cases e : f (.inr j) <;> simp [splice,e]
  rw [eq]
  exact ok _

theorem want_splice (A B : Seed m q h) (f : Coord m q → Bool) (c : Coord m q) :
    want (splice A B f) c = if f c then want B c else want A c := by
  cases c <;> simp only [splice,want] <;> split <;> rfl

theorem forced_splice (hh : 0 < h) (A B : Seed m q h) (f : Coord m q → Bool) :
    forced hh k i t (splice A B f) = misses (forced hh k i t A) (forced hh k i t B) f := by
  ext c
  rw [mem_misses]
  simp only [forced,mem_filter,want_splice]
  split <;> rfl

def picks (F : CoveringArray.Table (Coord m q) W) (A B : Seed m q h) :=
  fun w ↦ splice A B (F w)

def both (F : CoveringArray.Table (Coord m q) W) (A B : Seed m q h) :=
  Strata.join (picks F A B) (picks F B A)

variable (run : Replay.RealLog q hh k t) (ok : Compatible A B)
include run ok

theorem picks_iff :
    Near (picks F A B) k R i t ↔
    (Evidence.byLog q h k t).optimal.keep i = h ∧
      ∃ w, (misses (forced hh k i t A) (forced hh k i t B) (F w)).card ≤ R := by
  rw [Retention.near_graded (picks F A B) (fun w ↦ ok (F w)) run]
  simp only [picks,forced_splice]

theorem necessary (hit : Near (picks F A B) k R i t) :
    (forced hh k i t A ∩ forced hh k i t B).card ≤ R := by
  obtain ⟨w,low⟩ := ((picks_iff run ok).mp hit).2
  exact (card_le_card (must_miss _ _ (F w))).trans low

theorem sufficient (cover : Biased.Covers b r F) (top : (Evidence.byLog q h k t).optimal.keep i = h)
    (low : charge b r (forced hh k i t A) (forced hh k i t B) ≤ R) :
    Near (picks F A B) k R i t := by
  obtain ⟨w,fit⟩ := find_row cover (forced hh k i t A) (forced hh k i t B)
  exact (picks_iff run ok).mpr ⟨top,w,fit.trans low⟩

theorem both_le (hit : Near (both F A B) k R i t) :
    (forced hh k i t A ∩ forced hh k i t B).card ≤ R := by
  rcases (Strata.join_iff ..).mp hit with l|r
  · exact necessary run ok l
  rw [inter_comm]
  exact necessary run ok.symm r

theorem both_of_charge (cover : Biased.Covers b r F)
    (top : (Evidence.byLog q h k t).optimal.keep i = h)
    (low : min (charge b r (forced hh k i t A) (forced hh k i t B))
      (charge b r (forced hh k i t B) (forced hh k i t A)) ≤ R) :
    Near (both F A B) k R i t :=
  (Strata.join_iff ..).mpr ((min_le_iff.mp low).imp
    (sufficient run ok cover top) (sufficient run ok.symm cover top))

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Adjacent
