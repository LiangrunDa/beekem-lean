module

public import Proofs.BeeKEM.Security.SelectLevelsWalletGapCode

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Bands

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Neighborhood (Coord)
open Replay.Mixed (Seed)
open Replay.Nearby (Near)
open TracePlan (required)
open Cover (touched)
open Levels.Retention (forced Graded level want Good)

variable {t : Transcript (User m)} {i j : Slot q} {a : Coord m q}
    {k R d A B : Nat} {hh : 0 < h} {M N : Profile m q} {T : Finset (Coord m q)}

def paths (m q : Nat) (d : Fin (h+1)) : Seed m q h :=
  (fun _ ↦ decide (0 < d.val),fun _ ↦ d)

theorem graded (m q : Nat) (d : Fin (h+1)) : Graded (paths m q d) :=
  ⟨fun _ lt _ ↦ decide_eq_true ((by decide : 0 < 1).trans lt),fun _ _ _ ↦ Nat.le_succ _⟩

def threshold (d : Nat) : Coord m q → Nat
  | .inl _ => min 1 d
  | .inr _ => d

theorem want_eq (d : Fin (h+1)) (a : Coord m q) : want (paths m q d) a = threshold d.val a := by
  cases a with
  | inr => rfl
  | inl =>
    by_cases pos : 0 < d.val
    · simp [want,paths,pos,threshold,min_eq_left (show 1 ≤ d.val from pos)]
    simp [want,paths,threshold,Nat.eq_zero_of_not_pos pos]

theorem end_eq (hh : 0 < h) (i : Slot q) :
    Replay.Mixed.encode i (paths m q (Fin.last h)) = Profile.through m h i := by
  simp only [Replay.Mixed.encode,paths,Fin.val_last,decide_eq_true hh,Profile.through]
  congr 1
  funext j
  rcases lt_trichotomy j i with lt|eq|gt
  · simp [lt.ne,lt,lt.le]
  · simp [eq]
  simp [gt.ne',gt.not_gt,gt.not_ge]

def above (M : Profile m q) (T : Finset (Coord m q)) (d : Nat) :=
  T.filter fun a ↦ threshold d a < level M a

def below (N : Profile m q) (T : Finset (Coord m q)) (d : Nat) :=
  T.filter fun a ↦ level N a < threshold d a

theorem charged (hh : 0 < h) (k : Nat) (i : Slot q) (t : Transcript (User m))
    (d : Fin (h+1)) :
    forced hh k i t (paths m q d) =
      above (required hh i t) (touched i t.log) d.val ∪
      below (Evidence.byLog q h k t).optimal (touched i t.log) d.val := by
  ext a
  simp only [forced,above,below,mem_filter,mem_union,want_eq,and_or_left]

theorem separate (le : ∀ a, level M a ≤ level N a) (T : Finset (Coord m q)) (d : Nat) :
    Disjoint (above M T d) (below N T d) := by
  apply disjoint_left.mpr
  intro a high low
  exact ((mem_filter.mp high).2.trans_le (le a)).not_ge (mem_filter.mp low).2.le

theorem price (hh : 0 < h) (full : (Evidence.byLog q h k t).optimal.keep i = h)
    (d : Fin (h+1)) :
    (forced hh k i t (paths m q d)).card =
      (above (required hh i t) (touched i t.log) d.val).card +
      (below (Evidence.byLog q h k t).optimal (touched i t.log) d.val).card := by
  rw [charged]
  exact card_union_of_disjoint (separate
    (fun a ↦ (Retention.interval hh (Retention.mandatory hh full) a).2) _ _)

theorem far_iff (run : Replay.RealLog q hh k t)
    (full : (Evidence.byLog q h k t).optimal.keep i = h) :
    ¬ Near (paths (h := h) m q) k R i t ↔ ∀ d ≤ h,
      R < (above (required hh i t) (touched i t.log) d).card +
        (below (Evidence.byLog q h k t).optimal (touched i t.log) d).card := by
  rw [Retention.near_graded _ (graded m q) run,and_iff_right full,not_exists]
  simp only [price hh full,not_le]
  exact ⟨fun p d cap ↦ p ⟨d,Nat.lt_succ_of_le cap⟩,fun p d ↦ p d.val (Nat.le_of_lt_succ d.isLt)⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Bands
