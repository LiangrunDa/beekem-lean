module

public import Proofs.BeeKEM.Security.SelectLevelsAdjacentGap

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Adjacent

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Neighborhood (Coord)
open Replay.Mixed (Seed)
open Replay.Nearby (Near pending)
open TracePlan (required)
open Cover (touched)
open Levels.Retention (Graded forced level want)
open Strata (above below debt)
open Exposure (fee)

variable {t : Transcript (User m)} {i j : Slot q} {x : User m} {c u : Coord m q}
    {k R W d r b : Nat} {hh : 0 < h} {A B : Seed m q h}
open Levels.Retention.Pairing (Matching Clear)
open TracePlan (Contains)

variable {M N : Profile m q} {L : Finset (Coord m q)} {G : Finset (Coord m q × Coord m q)}

def Match (hh : 0 < h) (k : Nat) (i : Slot q) (t : Transcript (User m))
    (G : Finset (Coord m q × Coord m q)) : Prop :=
  Matching (gap h (required hh i t) (Evidence.byLog q h k t).optimal) (touched i t.log) G

theorem match_le (g : Match hh k i t G) (lt : d < h) : G.card ≤ fixed hh k i t d := by
  apply Retention.Pairing.Matching.cover g
  intro a ha c hc edge
  by_cases high : d+1 < level (required hh i t) a
  · exact .inl (high_iff.mpr ⟨ha,high⟩)
  exact .inr ((low_iff lt.le).mpr ⟨hc,Nat.lt_of_succ_lt_succ (edge.trans_le (not_lt.mp high))⟩)

variable (hh : 0 < h) (top : (Evidence.byLog q h k t).optimal.keep i = h)
include top

theorem optimum :
    ∃ d < h, ∃ G, Match hh k i t G ∧ G.card = fixed hh k i t d := by
  have le := Retention.upper (Retention.mandatory hh top)
  obtain ⟨L,_,clear,G,g,size⟩ :=
    Retention.Pairing.dual (p := gap h (required hh i t) (Evidence.byLog q h k t).optimal)
      (touched i t.log) (gap_trans hh le)
  obtain ⟨d,lt,ok⟩ := together hh (TracePlan.required_cap hh i t) clear
  have sub : high hh i t (d+1) ∪ low h k i t d ⊆ touched i t.log \ L := by
    intro c mem
    rcases mem_union.mp mem with hi|lo
    · obtain ⟨seen,above⟩ := high_iff.mp hi
      exact mem_sdiff.mpr ⟨seen,fun hit ↦ above.not_ge (ok c hit).1⟩
    obtain ⟨seen,below⟩ := (low_iff lt.le).mp lo
    exact mem_sdiff.mpr ⟨seen,fun hit ↦ below.not_ge (ok c hit).2⟩
  have sep := Disjoint.mono (high_sub hh d) (low_sub h k d) (disjoint hh top d)
  refine ⟨d,lt,G,g,le_antisymm (match_le (hh := hh) g lt) ?_⟩
  rw [fixed,← card_union_of_disjoint sep,size]
  exact card_le_card sub

theorem fixed_iff :
    (∃ d < h, fixed hh k i t d ≤ R) ↔ ¬ ∃ G, Match hh k i t G ∧ G.card = R+1 := by
  change _ ↔ ¬ ∃ G, Matching _ _ G ∧ G.card = R+1
  rw [← Retention.Pairing.bounded_iff_no]
  constructor
  · rintro ⟨_,lt,low⟩ G g
    exact (match_le (hh := hh) g lt).trans low
  intro all
  obtain ⟨d,lt,G,g,size⟩ := optimum hh top
  exact ⟨d,lt,size.ge.trans (all _ g)⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Adjacent
