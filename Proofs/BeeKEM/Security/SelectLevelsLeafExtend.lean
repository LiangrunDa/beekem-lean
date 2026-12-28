module

public import Proofs.BeeKEM.Security.SelectLevelsRecentAll

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.LeafChoice

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Neighborhood (Coord)
open Cover (touched)
open Replay.Mixed (Seed)
open Replay.Nearby (different edits Near pending)
open TracePlan (required Contains)

variable {E : Evidence m q h} {M N : Profile m q} {i j : Slot q}
    {t : Transcript (User m)} {k R : Nat} {a : Coord m q} {b : User m}

theorem bit_bound (x : Bool) : x.toNat ≤ 1 := by cases x <;> decide

def seed (hh : 0 < h) (F : Mask m q) : Seed m q h :=
  (F.initial,fun j ↦ ⟨(F.row j).toNat,Nat.lt_succ_of_le ((bit_bound _).trans hh)⟩)

def extend (E : Evidence m q h) (F : Mask m q) (M : Profile m q) : Profile m q where
  initial b := M.initial b || (F.initial b && E.initial b)
  keep j := max (M.keep j) (F.row j && E.row j).toNat

variable (F : Mask m q)

theorem enhanced (E : Evidence m q h) (M : Profile m q) : Contains (extend E F M) M :=
  ⟨fun b on ↦ by simp [extend,on],fun _ ↦ le_max_left _ _⟩

theorem extended_cap (hh : 0 < h) (high : ∀ j, M.keep j ≤ h) :
    ∀ j, (extend E F M).keep j ≤ h := by
  intro j
  exact max_le (high j) ((bit_bound _).trans hh)

theorem valid (ok : E.Valid M) : E.Valid (extend E F M) := by
  have le := enhanced F E M
  refine ⟨fun b on ↦ ?_,fun j ↦ ?_⟩
  · simp only [extend,Bool.or_eq_true,Bool.and_eq_true] at on
    rcases on with old|both
    · exact ok.1 b old
    exact both.2
  by_cases active : 0 < M.keep j
  · apply (ok.2 j).mono _ (n := q+1)
      ⟨le.1,fun r _ ↦ (min_le_left _ _).trans (le.2 r)⟩ j.isLt.le
    exact max_le le_rfl ((bit_bound _).trans active)
  simp only [extend,Nat.eq_zero_of_not_pos active,zero_max]
  refine ⟨?_,fun l _ _ lt ↦ ?_⟩
  · cases u : E.row j <;> simp
  exact ((bit_bound _).not_gt ((Nat.succ_le_succ (Nat.zero_le l)).trans_lt lt)).elim

theorem match_initial (le : Contains N M) (ok : E.Valid N) (matchAt : F.initial b = N.initial b) :
    F.initial b = (extend E F M).initial b := by
  have mono := le.1 b
  have allowed := ok.1 b
  simp only [extend]
  grind

theorem match_row (le : Contains N M) (ok : E.Valid N) (matchAt : (F.row j).toNat = N.keep j) :
    (F.row j).toNat = (extend E F M).keep j := by
  have low := le.2 j
  have allowed := (ok.2 j).1
  simp only [extend]
  cases u : F.row j <;> rw [u] at matchAt
  · change 0 = N.keep j at matchAt
    simp only [Bool.false_and,Bool.toNat_false]
    omega
  change 1 = N.keep j at matchAt
  rw [allowed (by omega),Bool.true_and,Bool.toNat_true]
  omega

theorem edits_subset (hh : 0 < h) (le : Contains N M) (ok : E.Valid N) :
    edits i t (seed hh F) (extend E F M) ⊆ edits i t (seed hh F) N := by
  unfold edits Biased.used
  intro a mem
  obtain ⟨inLog,diff⟩ := mem_filter.mp mem
  refine mem_filter.mpr ⟨inLog,?_⟩
  cases a with
  | inl b =>
    exact decide_eq_true (mt (match_initial F (b := b) le ok)
      (of_decide_eq_true diff))
  | inr j =>
    exact decide_eq_true (mt (match_row F (j := j) le ok)
      (of_decide_eq_true diff))

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.LeafChoice
