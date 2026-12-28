module

public import Proofs.BeeKEM.Security.SelectLevelsBandsPath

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

def Split (M N : Profile m q) (T : Finset (Coord m q)) (A B d : Nat) : Prop :=
  0 < d ∧ A < (above M T (d-1)).card ∧ B < (below N T d).card

theorem above_end (hh : 0 < h) (cap : ∀ j, M.keep j ≤ h) (T : Finset (Coord m q)) :
    above M T h = ∅ := by
  apply eq_empty_of_forall_notMem
  intro a mem
  have more := (mem_filter.mp mem).2
  cases a with
  | inr j => exact (cap j).not_gt more
  | inl x =>
    rw [threshold,min_eq_left hh] at more
    exact (LeafChoice.bit_bound _).not_gt more

theorem below_begin (N : Profile m q) (T : Finset (Coord m q)) :
    below N T 0 = ∅ := by
  apply eq_empty_of_forall_notMem
  intro a mem
  have less := (mem_filter.mp mem).2
  cases a <;> simp [threshold] at less

theorem crossing (hh : 0 < h) (cap : ∀ j, M.keep j ≤ h)
    (far : ∀ d ≤ h, A + B < (above M T d).card + (below N T d).card) :
    ∃ d ≤ h, Split M N T A B d := by
  have existsSmall : ∃ d, d ≤ h ∧ (above M T d).card ≤ A :=
    ⟨h,le_rfl,by simp [above_end hh cap]⟩
  let d := Nat.find existsSmall
  obtain ⟨bound,low⟩ : d ≤ h ∧ (above M T d).card ≤ A := Nat.find_spec existsSmall
  have high : B < (below N T d).card := by
    have := far d bound
    omega
  have pos : 0 < d := by
    by_contra! eq
    rw [Nat.eq_zero_of_le_zero eq,below_begin,card_empty] at high
    omega
  exact ⟨d,bound,pos,lt_of_not_ge fun small ↦
    Nat.find_min existsSmall (show d-1 < d by omega) ⟨by omega,small⟩,high⟩

theorem split_of_far (run : Replay.RealLog q hh k t)
    (full : (Evidence.byLog q h k t).optimal.keep i = h)
    (far : ¬ Near (paths (h := h) m q) k (A+B) i t) :
    ∃ d ≤ h, Split (required hh i t) (Evidence.byLog q h k t).optimal (touched i t.log) A B d :=
  crossing hh (TracePlan.required_cap hh i t) ((far_iff run full).mp far)

theorem high_level (pos : 0 < d) (mem : a ∈ above M T (d-1)) : d ≤ level M a := by
  have high := (mem_filter.mp mem).2
  cases a with
  | inr => simp only [threshold] at high; omega
  | inl x =>
    have cap : level M (.inl x) ≤ 1 := LeafChoice.bit_bound _
    simp only [threshold] at high
    omega

theorem low_level (mem : a ∈ below N T d) : level N a < d := by
  have low := (mem_filter.mp mem).2
  cases a with
  | inr => exact low
  | inl => exact low.trans_le (min_le_right ..)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Bands
