module

public import Proofs.BeeKEM.Security.SelectLevelsRetentionPush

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

namespace Pairing

def Clear {α : Type*} (p : α → α → Prop) (L : Finset α) : Prop :=
  ∀ a ∈ L, ∀ b ∈ L, ¬ p a b

end Pairing

open Pairing (Clear)

variable {t : Transcript (User m)} {i j : Slot q} {a b u : Coord m q}
    {c : Seed m q h} {M N : Profile m q} {k R W : Nat} {hh : 0 < h}
    {L J : Finset (Coord m q)}

theorem clear_of_eq (ok : Good (Evidence.byLog q h k t) i M)
    (matchAll : ∀ a ∈ L, level M a = want c a) : Clear (Push k i t c) L := by
  intro a ha b hb edge
  exact (edge M ok (matchAll a ha).ge).not_ge (matchAll b hb).le

theorem clear_pieces (hh : 0 < h) (clear : Clear (Push k i t c) L) (ha : a ∈ L) :
    Good (Evidence.byLog q h k t) i (raised hh i t c a) ∧
      ∀ b ∈ L, level (raised hh i t c a) b ≤ want c b := by
  refine ⟨⟨?_,raised_deep ..,raised_cap hh i t c a⟩,?_⟩
  · by_contra no
    exact clear a ha a ha ((push_iff hh).mpr (.inl no))
  intro b hb
  exact le_of_not_gt fun lt ↦ clear a ha b hb ((push_iff hh).mpr (.inr lt))

theorem build (hh : 0 < h) (top : (Evidence.byLog q h k t).optimal.keep i = h)
    (clear : Clear (Push k i t c) L) (sub : J ⊆ L) :
    ∃ M, Good (Evidence.byLog q h k t) i M ∧ (∀ a ∈ J, want c a ≤ level M a) ∧
      ∀ b ∈ L, level M b ≤ want c b := by
  induction J using Finset.induction_on with
  | empty =>
    refine ⟨_,mandatory hh top,by simp,?_⟩
    intro b hb
    obtain ⟨ok,upper⟩ := clear_pieces hh clear hb
    exact (level_le (TracePlan.least_required hh ok.1 ok.2.1.ge) b).trans (upper b hb)
  | @insert a S _ ih =>
    obtain ⟨M,ok,lo,hi⟩ := ih ((subset_insert a S).trans sub)
    obtain ⟨step,upper⟩ := clear_pieces hh clear (sub (mem_insert_self a S))
    refine ⟨_,ok.merge step,?_,fun b hb ↦ ?_⟩
    · intro b mem
      rw [level_merge]
      rcases mem_insert.mp mem with rfl|old
      · exact (raised_want ..).trans (le_max_right ..)
      exact (lo b old).trans (le_max_left ..)
    rw [level_merge]
    exact max_le (hi b hb) (upper b hb)

theorem clear_iff (hh : 0 < h) (top : (Evidence.byLog q h k t).optimal.keep i = h) :
    Clear (Push k i t c) L ↔
    ∃ M, Good (Evidence.byLog q h k t) i M ∧ ∀ a ∈ L, level M a = want c a := by
  constructor
  · intro clear
    obtain ⟨M,ok,lo,hi⟩ := build hh top clear (Subset.refl L)
    exact ⟨M,ok,fun a mem ↦ le_antisymm (hi a mem) (lo a mem)⟩
  rintro ⟨M,ok,eq⟩
  exact clear_of_eq ok eq

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Retention
