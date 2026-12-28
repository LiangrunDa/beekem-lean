module

public import Proofs.BeeKEM.Security.SelectLevelsRetentionMeet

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

def asProfile (c : Seed m q h) : Profile m q := ⟨c.1,fun j ↦ (c.2 j).val⟩

theorem level_asProfile (c : Seed m q h) (a : Coord m q) :
    level (asProfile c) a = want c a := by cases a <;> rfl

def project (hh : 0 < h) (k : Nat) (i : Slot q) (t : Transcript (User m)) (c : Seed m q h) :=
  (required hh i t).merge (meet (Evidence.byLog q h k t).optimal (asProfile c))

def forced (hh : 0 < h) (k : Nat) (i : Slot q) (t : Transcript (User m)) (c : Seed m q h) :=
  (touched i t.log).filter fun a ↦ want c a < level (required hh i t) a ∨
    level (Evidence.byLog q h k t).optimal a < want c a

theorem upper {E : Evidence m q h} (ok : Good E i M) : Contains E.optimal M := by
  refine ⟨fun x on ↦ ?_,fun j ↦ ?_⟩
  · exact ok.1.mark_optimal (a := init x) on
  have le := ok.1.le_optimal j
  rwa [min_eq_left (ok.2.2 j)] at le

theorem interval (hh : 0 < h) (ok : Good (Evidence.byLog q h k t) i M) (a : Coord m q) :
    level (required hh i t) a ≤ level M a ∧ level M a ≤ level (Evidence.byLog q h k t).optimal a :=
  ⟨level_le (TracePlan.least_required hh ok.1 ok.2.1.ge) a,level_le (upper ok) a⟩

theorem forced_le (hh : 0 < h) (ok : Good (Evidence.byLog q h k t) i M) :
    forced hh k i t c ⊆ edits i t c M := by
  intro a mem
  obtain ⟨seen,hi|low⟩ := mem_filter.mp mem
  · exact mem_edits.mpr ⟨seen,(hi.trans_le (interval hh ok a).1).ne'⟩
  exact mem_edits.mpr ⟨seen,((interval hh ok a).2.trans_lt low).ne⟩

theorem projected (hh : 0 < h) (top : (Evidence.byLog q h k t).optimal.keep i = h)
    (valid : (Evidence.byLog q h 0 t).Valid (asProfile c)) :
    Good (Evidence.byLog q h k t) i (project hh k i t c) := by
  let E := Evidence.byLog q h k t
  have low := mandatory hh top
  have cap (j : Slot q) : (meet E.optimal (asProfile c)).keep j ≤ h :=
    (min_le_left _ _).trans (E.optimal_le j)
  refine ⟨valid_merge low.1 (valid_meet_zero E.optimal_valid valid E.optimal_le),?_,
    fun j ↦ max_le (low.2.2 j) (cap j)⟩
  simp only [project,Profile.merge,TracePlan.required_deep]
  exact max_eq_left (cap i)

theorem projected_edits (hh : 0 < h) (top : (Evidence.byLog q h k t).optimal.keep i = h)
    (valid : (Evidence.byLog q h 0 t).Valid (asProfile c)) :
    edits i t c (project hh k i t c) = forced hh k i t c := by
  refine Subset.antisymm ?_ (forced_le hh (projected hh top valid))
  intro a mem
  obtain ⟨seen,ne⟩ := mem_edits.mp mem
  rw [project,level_merge,level_meet,level_asProfile] at ne
  refine mem_filter.mpr ⟨seen,?_⟩
  exact or_iff_not_imp_left.mpr fun up ↦ lt_of_not_ge fun down ↦
    ne (by rw [min_eq_right down,max_eq_right (not_lt.mp up)])

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Retention
