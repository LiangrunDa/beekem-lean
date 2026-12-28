module

public import Proofs.BeeKEM.Security.SelectLevelsRetentionGrade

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

theorem projected_minimal (hh : 0 < h) (ok : Good (Evidence.byLog q h k t) i M)
    (valid : (Evidence.byLog q h 0 t).Valid (asProfile c)) :
    edits i t c (project hh k i t c) ⊆ edits i t c M := by
  rw [projected_edits hh ok.full valid]
  exact forced_le hh ok

theorem self_iff (hh : 0 < h) (top : (Evidence.byLog q h k t).optimal.keep i = h)
    (valid : (Evidence.byLog q h 0 t).Valid (asProfile c)) :
    Push k i t c a a ↔ want c a < level (required hh i t) a ∨
      level (Evidence.byLog q h k t).optimal a < want c a := by
  constructor
  · intro loop
    by_contra! inside
    have agree : level (project hh k i t c) a = want c a := by
      rw [project,level_merge,level_meet,level_asProfile,min_eq_right inside.2,
        max_eq_right inside.1]
    exact (loop _ (projected hh top valid) agree.ge).not_ge agree.le
  intro bad M ok high
  rcases bad with lo|hi
  · exact lo.trans_le (interval hh ok a).1
  exact (hi.not_ge (high.trans (interval hh ok a).2)).elim

theorem edge_loop (hh : 0 < h) (top : (Evidence.byLog q h k t).optimal.keep i = h)
    (valid : (Evidence.byLog q h 0 t).Valid (asProfile c)) (edge : Push k i t c a b) :
    Push k i t c a a ∨ Push k i t c b b := by
  by_contra! neither
  have fit (x) (no : ¬ Push k i t c x x) : level (project hh k i t c) x = want c x := by
    rw [self_iff hh top valid] at no
    push Not at no
    rw [project,level_merge,level_meet,level_asProfile,min_eq_right no.2,max_eq_right no.1]
  exact (edge _ (projected hh top valid) (fit a neither.1).ge).not_ge (fit b neither.2).le

theorem near_forced (hh : 0 < h) (ref : Fin W → Seed m q h)
    (valid : ∀ a, (Evidence.byLog q h 0 t).Valid (asProfile (ref a))) :
    Near ref k R i t ↔ (Evidence.byLog q h k t).optimal.keep i = h ∧
      ∃ a, (forced hh k i t (ref a)).card ≤ R := by
  constructor
  · intro yes
    refine ⟨yes.full,?_⟩
    obtain ⟨a,M,v,deep,cap,le⟩ := yes
    exact ⟨a,(card_le_card (forced_le hh ⟨v,deep,cap⟩)).trans le⟩
  rintro ⟨top,a,le⟩
  obtain ⟨v,deep,cap⟩ := projected hh top (valid a)
  exact ⟨a,_,v,deep,cap,by rw [projected_edits hh top (valid a)]; exact le⟩

theorem near_graded (ref : Fin W → Seed m q h) (grade : ∀ a, Graded (ref a))
    (run : Replay.RealLog q hh k t) :
    Near ref k R i t ↔ (Evidence.byLog q h k t).optimal.keep i = h ∧
      ∃ a, (forced hh k i t (ref a)).card ≤ R :=
  near_forced hh ref fun a ↦ (grade a).valid run

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Retention
