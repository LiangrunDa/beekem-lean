module

public import Proofs.BeeKEM.Security.SelectLevelsBandsRead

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

variable {c : Label m q h A B}

def Divides (c : Label m q h A B) (M : Profile m q) : Prop :=
  (∀ x, c.1.val ≤ level M (c.2.1 x)) ∧
    ∀ y, level M (c.2.2 y) < threshold c.1.val (c.2.2 y)

def Fixed (k : Nat) (i : Slot q) (t : Transcript (User m)) (c : Label m q h A B) : Prop :=
  0 < c.1.val ∧ Listed (touched i t.log) c.2.1 ∧ Listed (touched i t.log) c.2.2 ∧
    ∀ M, Good (Evidence.byLog q h k t) i M → Divides c M

theorem fixed_iff (hh : 0 < h) (full : (Evidence.byLog q h k t).optimal.keep i = h) :
    Fixed k i t c ↔ Named (required hh i t) (Evidence.byLog q h k t).optimal (touched i t.log) c := by
  constructor
  · rintro ⟨pos,⟨inj,one⟩,⟨dist,two⟩,all⟩
    have high := (all _ (Retention.mandatory hh full)).1
    have low := (all _ ⟨Evidence.optimal_valid _,full,Evidence.optimal_le _⟩).2
    refine ⟨pos,⟨inj,fun x ↦ mem_filter.mpr ⟨one x,?_⟩⟩,
      dist,fun y ↦ mem_filter.mpr ⟨two y,low y⟩⟩
    have le : threshold (c.1.val-1) (c.2.1 x) ≤ c.1.val-1 := by
      cases c.2.1 x with
      | inl => exact min_le_right ..
      | inr => exact le_rfl
    exact (le.trans_lt (Nat.sub_lt pos (by decide : 0 < 1))).trans_le (high x)
  rintro ⟨pos,⟨inj,one⟩,⟨dist,two⟩⟩
  refine ⟨pos,⟨inj,fun x ↦ (mem_filter.mp (one x)).1⟩,⟨dist,fun y ↦
    (mem_filter.mp (two y)).1⟩,fun M ok ↦ ⟨fun x ↦ ?_,fun y ↦ ?_⟩⟩
  · exact (high_level pos (one x)).trans (Retention.interval hh ok _).1
  exact (Retention.interval hh ok _).2.trans_lt (mem_filter.mp (two y)).2

theorem Divides.gap (sep : Divides c M) (x : Fin (A+1)) (y : Fin (B+1)) :
    level M (c.2.2 y) < level M (c.2.1 x) := by
  have low : threshold c.1.val (c.2.2 y) ≤ c.1.val := by
    cases c.2.2 y with
    | inl => exact min_le_right ..
    | inr => exact le_rfl
  exact (sep.2 y).trans_le (low.trans (sep.1 x))

theorem Fixed.distinct (ok : Fixed k i t c) (hh : 0 < h)
    (full : (Evidence.byLog q h k t).optimal.keep i = h) :
    Function.Injective (Sum.elim c.2.1 c.2.2) := by
  have gap := (ok.2.2.2 _ (Retention.mandatory hh full)).gap
  have ne : ∀ x y, c.2.1 x ≠ c.2.2 y := by
    intro x y eq
    exact (gap x y).ne (congrArg _ eq.symm)
  rintro (x|y) (x'|y') eq
  · exact congrArg _ (ok.2.1.1 eq)
  · exact (ne _ _ eq).elim
  · exact (ne _ _ eq.symm).elim
  exact congrArg _ (ok.2.2.1.1 eq)

theorem read_fixed (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t)
    (full : (Evidence.byLog q h k t).optimal.keep i = h)
    (far : ¬ Near (paths (h := h) m q) k (A+B) i t) :
    Fixed k i t (read h A B k i t).value :=
  (fixed_iff hh full).mpr (read_named run hit full far)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Bands
