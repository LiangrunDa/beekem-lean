module

public import Proofs.BeeKEM.Security.SelectLevelsRetentionLoop

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Strata

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Neighborhood (Coord)
open Replay.Mixed (Seed)
open Replay.Nearby (Near pending)
open TracePlan (required)
open Cover (touched)
open Levels.Retention (forced Graded level want Good)
open LeafChoice (blocked)

variable {t : Transcript (User m)} {i j u : Slot q} {x : User m}
    {k R W d : Nat} {hh : 0 < h} {M N : Profile m q}

def flat (m q : Nat) (d : Fin (h+1)) : Seed m q h :=
  (fun _ ↦ true,fun _ ↦ d)

theorem flat_graded (m q : Nat) (d : Fin (h+1)) : Graded (flat m q d) :=
  ⟨fun _ _ _ ↦ rfl,fun _ _ _ ↦ Nat.le_succ _⟩

def outside (S : Finset (Slot q)) (M N : Profile m q) (d : Nat) :=
  S.filter fun j ↦ d < M.keep j ∨ N.keep j < d

def rows (hh : 0 < h) (k : Nat) (i : Slot q) (t : Transcript (User m)) (d : Nat) :=
  outside (touched i t.log).toRight (required hh i t) (Evidence.byLog q h k t).optimal d

theorem outside_iff {S : Finset (Slot q)} : j ∈ outside S M N d ↔
    j ∈ S ∧ (d < M.keep j ∨ N.keep j < d) := mem_filter

theorem flat_left (hh : 0 < h) (d : Fin (h+1)) :
    (forced hh k i t (flat m q d)).toLeft = blocked k t := by
  rw [← LeafChoice.initial_true (i := i) (h := h) (required hh i t)]
  ext x
  have le := LeafChoice.bit_bound ((required hh i t).initial x)
  simp only [forced,mem_toLeft,mem_filter,flat,level,want,Bool.toNat_true,le.not_gt,false_or,
    Evidence.initial_eq,LeafChoice.initialCosts]
  cases (Evidence.byLog q h k t).initial x <;> simp

theorem flat_right (hh : 0 < h) (d : Fin (h+1)) :
    (forced hh k i t (flat m q d)).toRight = rows hh k i t d.val := by
  ext j
  rw [mem_toRight,forced,mem_filter,rows,outside_iff,mem_toRight]
  rfl

theorem forced_card (hh : 0 < h) (d : Fin (h+1)) :
    (forced hh k i t (flat m q d)).card = (blocked k t).card + (rows hh k i t d).card := by
  rw [← card_toLeft_add_card_toRight,flat_left,flat_right]

theorem flat_iff (run : Replay.RealLog q hh k t) :
    Near (flat (h := h) m q) k R i t ↔ (Evidence.byLog q h k t).optimal.keep i = h ∧
      ∃ d ≤ h, (blocked k t).card + (rows hh k i t d).card ≤ R := by
  rw [Retention.near_graded _ (flat_graded m q) run]
  refine and_congr_right fun _ ↦ ?_
  simp only [forced_card hh]
  exact ⟨fun ⟨d,le⟩ ↦ ⟨_,Nat.le_of_lt_succ d.isLt,le⟩,
    fun ⟨d,small,le⟩ ↦ ⟨⟨d,Nat.lt_succ_of_le small⟩,le⟩⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Strata
