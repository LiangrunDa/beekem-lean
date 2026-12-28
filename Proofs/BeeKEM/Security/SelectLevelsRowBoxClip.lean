module

public import Proofs.BeeKEM.Security.SelectLevelsRowBox

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.RowBox

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Neighborhood (Coord)
open Replay.Mixed (Seed)
open Replay.Nearby (Near edits pending)
open TracePlan (required Contains)
open Cover (touched)
open Levels.Retention (Good forced level want meet asProfile)

variable {t : Transcript (User m)} {i j : Slot q} {x : User m} {a : Coord m q}
    {k R W d r b : Nat} {hh : 0 < h} {E : Evidence m q h}
    {M N V : Profile m q} {c : Seed m q h}

variable {T : Finset (Coord m q)}

def clip (M N : Profile m q) (c : Seed m q h) := M.merge (meet N (asProfile c))

def outside (M N : Profile m q) (c : Seed m q h) (T : Finset (Coord m q)) :=
  T.filter fun a ↦ want c a < level M a ∨ level N a < want c a

def changes (c : Seed m q h) (V : Profile m q) (T : Finset (Coord m q)) :=
  T.filter fun a ↦ level V a ≠ want c a

theorem changes_eq (i : Slot q) (t : Transcript (User m)) (c : Seed m q h) (V : Profile m q) :
    changes c V (touched i t.log) = edits i t c V := by
  ext a
  rw [changes,mem_filter,Retention.mem_edits]

theorem clip_inside (le : Contains N M) (c : Seed m q h) : Inside M N (clip M N c) := by
  refine ⟨⟨fun x on ↦ Bool.or_eq_true_iff.mpr (.inl on),fun _ ↦ le_max_left ..⟩,
    fun x on ↦ ?_,fun j ↦ max_le (le.2 j) (min_le_left ..)⟩
  exact (Bool.or_eq_true_iff.mp on).elim (le.1 x) ((Retention.left_meet _ _).1 x)

theorem mandatory (within : Inside M N V) : outside M N c T ⊆ changes c V T := by
  intro a mem
  obtain ⟨hit,low|high⟩ := mem_filter.mp mem
  · exact mem_filter.mpr ⟨hit,(low.trans_le (Retention.level_le within.1 a)).ne'⟩
  exact mem_filter.mpr ⟨hit,((Retention.level_le within.2 a).trans_lt high).ne⟩

theorem clip_changes (le : Contains N M) (c : Seed m q h) (T : Finset (Coord m q)) :
    changes c (clip M N c) T = outside M N c T := by
  refine Subset.antisymm ?_ (mandatory (clip_inside le c))
  intro a mem
  obtain ⟨seen,ne⟩ := mem_filter.mp mem
  rw [clip,Retention.level_merge,Retention.level_meet,Retention.level_asProfile] at ne
  refine mem_filter.mpr ⟨seen,or_iff_not_imp_left.mpr fun high ↦ ?_⟩
  exact lt_of_not_ge fun low ↦ ne (by rw [min_eq_right low,max_eq_right (not_lt.mp high)])

def CloseTo (E : Evidence m q h) (i : Slot q) (T : Finset (Coord m q)) (R : Nat)
    (c : Seed m q h) : Prop := ∃ V, Good E i V ∧ (changes c V T).card ≤ R

theorem close_iff :
    CloseTo E i T R c ↔ ∃ M, Good E i M ∧ (outside M (roof E M) c T).card ≤ R := by
  constructor
  · rintro ⟨M,ok,le⟩
    exact ⟨M,ok,(card_le_card (mandatory ⟨reflexive M,lower_le ok⟩)).trans le⟩
  rintro ⟨M,ok,le⟩
  exact ⟨_,good_inside ok (clip_inside (lower_le ok) c),by
    rw [clip_changes (lower_le ok)]
    exact le⟩

theorem near_iff (F : Fin W → Seed m q h) : Near F k R i t ↔
    ∃ w, CloseTo (Evidence.byLog q h k t) i (touched i t.log) R (F w) := by
  simp only [Near,CloseTo,changes_eq,Good,and_assoc]

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.RowBox
