module

public import Proofs.BeeKEM.Security.SelectLevelsAuthorsAll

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

def level (M : Profile m q) : Coord m q → Nat
  | .inl x => (M.initial x).toNat
  | .inr j => M.keep j

def want (c : Seed m q h) : Coord m q → Nat
  | .inl x => (c.1 x).toNat
  | .inr j => (c.2 j).val

theorem level_le (le : Contains N M) (a : Coord m q) : level M a ≤ level N a := by
  cases a with
  | inr j => exact le.2 j
  | inl x =>
    cases yes : M.initial x
    · simp [level,yes]
    simp [level,yes,le.1 x yes]

theorem level_merge (M N : Profile m q) (a : Coord m q) :
    level (M.merge N) a = max (level M a) (level N a) := by
  cases a with
  | inr j => rfl
  | inl x =>
    simp only [Profile.merge,level]
    cases M.initial x <;> cases N.initial x <;> rfl

theorem different_iff : different c M a = true ↔ level M a ≠ want c a := by
  cases a with
  | inl x =>
    simp only [different,level,want,decide_eq_true_eq]
    cases c.1 x <;> cases M.initial x <;> decide
  | inr j => simp [different,level,want,ne_comm]

theorem mem_edits : a ∈ edits i t c M ↔ a ∈ touched i t.log ∧ level M a ≠ want c a := by
  rw [edits,Biased.used,mem_filter,different_iff]

theorem valid_merge {E : Evidence m q h} (left : E.Valid M) (right : E.Valid N) :
    E.Valid (M.merge N) := by
  refine ⟨fun x yes ↦ ?_,fun j ↦ ?_⟩
  · rcases Bool.or_eq_true_iff.mp yes with on | on
    · exact left.1 x on
    exact right.1 x on
  rcases le_total (M.keep j) (N.keep j) with le | le
  · apply (right.2 j).mono (max_le le le_rfl) _ le_rfl
    exact ⟨fun _ on ↦ Bool.or_eq_true_iff.mpr (.inr on),
      fun _ _ ↦ (min_le_left _ _).trans (le_max_right _ _)⟩
  exact (left.2 j).mono (max_le le_rfl le)
    ⟨fun _ on ↦ Bool.or_eq_true_iff.mpr (.inl on),
      fun _ _ ↦ (min_le_left _ _).trans (le_max_left _ _)⟩ le_rfl

def Good (E : Evidence m q h) (i : Slot q) (M : Profile m q) :=
  E.Valid M ∧ M.keep i = h ∧ ∀ j, M.keep j ≤ h

variable {E : Evidence m q h}

theorem Good.full (ok : Good E i M) : E.optimal.keep i = h :=
  TracePlan.full_of_valid ok.1 ok.2.1.ge

theorem Good.merge (left : Good E i M) (right : Good E i N) : Good E i (M.merge N) :=
  ⟨valid_merge left.1 right.1,by simp [Profile.merge,left.2.1,right.2.1],
    fun j ↦ max_le (left.2.2 j) (right.2.2 j)⟩

theorem mandatory (hh : 0 < h) (top : (Evidence.byLog q h k t).optimal.keep i = h) :
    Good (Evidence.byLog q h k t) i (required hh i t) :=
  ⟨LeafChoice.mandatory_valid hh top,TracePlan.required_deep ..,TracePlan.required_cap hh i t⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Retention
