module

public import Proofs.BeeKEM.Security.SelectLevelsQuantileShare

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Intervals

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Neighborhood (Coord)
open Replay.Mixed (Seed)
open Replay.Nearby (Near)
open TracePlan (required Contains)
open Cover (touched)
open Levels.Retention (Good level want)
open RowBox (CloseTo roof)
open Density (Needed Works Dense)

variable {t : Transcript (User m)} {i j : Slot q} {x : User m} {a : Coord m q}
    {k R W d r b : Nat} {hh : 0 < h} {E : Evidence m q h}
    {M N V : Profile m q} {c : Seed m q h}
variable {T : Finset (Coord m q)} {B : Nat} {w : Weight}

namespace Quantile

open scoped Classical

variable {X : Type} {D : Finset X} {F : X → Profile m q}

open Replay.Mixed (encode)
open Replay.Nearby (Colors edits change)

variable {L J : Nat} {A : CoveringArray.Table (Coord m q) L} {Y : Fin J → Colors q h}

theorem change_iff (v : Coord m q → Bool) (y : Colors q h) (a : Coord m q) :
    want (change c v y) a ≠ want c a ↔ v a = true := by
  cases a with
  | inl x =>
    simp only [change,want]
    cases v (.inl x) <;> cases c.1 x <;> decide
  | inr j =>
    by_cases act : v (.inr j) = true
    · simp only [want,change,act,ite_true,iff_true]
      exact fun eq ↦ Fin.succAbove_ne _ _ (Fin.ext eq)
    simp [want,change,act]

theorem used_change (c : Seed m q h) (v : Coord m q → Bool) (y : Colors q h) :
    Biased.used i t v = edits i t c (encode i (change c v y)) := by
  ext a
  rw [Biased.used,mem_filter,Retention.mem_edits]
  exact and_congr_right fun ha ↦ by rw [match_own _ ha,change_iff]

theorem patch (hh : 0 < h) (mask : Biased.Covers d R A)
    (paint : Replay.Nearby.Covers R Y) (small : (touched i t.log).card ≤ d*R)
    (yes : Density.Serves k R i c t) :
    ∃ a b, (Biased.used i t (A a)).card ≤ R ∧
      Density.Serves k 0 i (change c (A a) (Y b)) t := by
  obtain ⟨M,good,few⟩ := yes
  rw [RowBox.changes_eq] at few
  obtain ⟨a,b,agree⟩ := Replay.Nearby.reach hh mask paint good.2.2 small few
  refine ⟨a,b,?_,M,good,?_⟩
  · rw [used_change c _ (Y b),Replay.Nearby.edits_eq agree]
    exact few
  rw [RowBox.changes_eq,Density.agrees_iff]
  exact agree

theorem share_patch {α : Type} [Fintype α] [Nonempty α] {p : α → Seed m q h}
    (hh : 0 < h) (mask : Biased.Covers d R A)
    (paint : Replay.Nearby.Covers R Y) (small : (touched i t.log).card ≤ d*R)
    (yes : Dense p B k R i t) :
    ∃ a b, (Biased.used i t (A a)).card ≤ R ∧
      Dense (fun u ↦ change (p u) (A a) (Y b)) (B * (L*J)) k 0 i t := by
  let f := fun r : Fin L × Fin J ↦ (Biased.used i t (A r.1)).card ≤ R
  let g := fun (r : Fin L × Fin J) u ↦ change (p u) (A r.1) (Y r.2)
  have ex (u) (ok : Density.Serves k R i (p u) t) :
      ∃ r, f r ∧ Density.Serves k 0 i (g r u) t := by
    obtain ⟨a,b,res⟩ := patch hh mask paint small ok
    exact ⟨(a,b),res⟩
  obtain ⟨⟨a,b⟩,few,cover⟩ := share yes f g ex
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at cover
  exact ⟨a,b,few,cover⟩

end Quantile

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Intervals
