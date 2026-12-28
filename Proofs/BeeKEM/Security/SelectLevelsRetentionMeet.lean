module

public import Proofs.BeeKEM.Security.SelectLevelsRetentionAll

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Retention

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Neighborhood (Coord)
open Replay.Mixed (Seed)
open Replay.Nearby (different edits Near pending)
open TracePlan (required Contains extract)
open Cover (touched)

variable {t : Transcript (User m)} {i j : Slot q} {a b u : Coord m q}
    {c : Seed m q h} {M N : Profile m q} {k R W : Nat} {hh : 0 < h}
    {L J : Finset (Coord m q)}

def meet (M N : Profile m q) : Profile m q where
  initial x := M.initial x && N.initial x
  keep j := min (M.keep j) (N.keep j)

theorem level_meet (M N : Profile m q) (a : Coord m q) :
    level (meet M N) a = min (level M a) (level N a) := by
  cases a with
  | inr => rfl
  | inl x =>
    simp only [level,meet]
    cases M.initial x <;> cases N.initial x <;> rfl

theorem left_meet (M N : Profile m q) : Contains M (meet M N) :=
  ⟨fun _ on ↦ (Bool.and_eq_true_iff.mp on).1,fun _ ↦ min_le_left ..⟩

theorem right_meet (M N : Profile m q) : Contains N (meet M N) :=
  ⟨fun _ on ↦ (Bool.and_eq_true_iff.mp on).2,fun _ ↦ min_le_right ..⟩

theorem meet_of {F : Profile m q} (one : Contains M F) (two : Contains N F) :
    Contains (meet M N) F :=
  ⟨fun x on ↦ Bool.and_eq_true_iff.mpr ⟨one.1 x on,two.1 x on⟩,
    fun j ↦ le_min (one.2 j) (two.2 j)⟩

theorem valid_meet (left : (Evidence.byLog q h k t).Valid M)
    (right : (Evidence.byLog q h k t).Valid N) (cap : ∀ j, M.keep j ≤ h) :
    (Evidence.byLog q h k t).Valid (meet M N) := by
  refine ⟨fun x on ↦ left.1 x ((left_meet M N).1 x on),fun j ↦ ?_⟩
  let d := (meet M N).keep j
  by_cases pos : 0 < d
  · let l : Fin h := ⟨d-1,(Nat.sub_lt pos Nat.one_pos).trans_le
      (((left_meet M N).2 j).trans (cap j))⟩
    have under : l.val < d := Nat.sub_lt pos Nat.one_pos
    have on : M.mark (focus j l) = true :=
      decide_eq_true (under.trans_le ((left_meet M N).2 j))
    have on' : N.mark (focus j l) = true :=
      decide_eq_true (under.trans_le ((right_meet M N).2 j))
    have v := TracePlan.extract_valid left on
    have sub := meet_of (TracePlan.least left on) (TracePlan.least right on')
    have rise : d ≤ (extract (Evidence.byLog q h k t) (focus j l)).keep j := by
      have hi : l.val < (extract (Evidence.byLog q h k t) (focus j l)).keep j :=
        of_decide_eq_true (TracePlan.start (Evidence.byLog q h k t) (focus j l))
      exact le_trans (by change d ≤ d-1+1; omega) hi
    exact (v.2 j).mono rise ⟨sub.1,fun r _ ↦ (min_le_left _ _).trans (sub.2 r)⟩ le_rfl
  exact ⟨fun p ↦ (pos p).elim,fun _ _ _ p ↦ (pos (Nat.zero_lt_of_lt p)).elim⟩

theorem valid_meet_zero (left : (Evidence.byLog q h k t).Valid M)
    (right : (Evidence.byLog q h 0 t).Valid N) (cap : ∀ j, M.keep j ≤ h) :
    (Evidence.byLog q h k t).Valid (meet M N) := by
  obtain ⟨zero,free⟩ := TracePlan.valid_iff.mp left
  have sub := (left_meet M N).leaves
  exact TracePlan.transfer (valid_meet zero right cap) (free.down sub.1 sub.2)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Retention
