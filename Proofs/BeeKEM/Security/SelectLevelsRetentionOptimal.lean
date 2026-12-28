module

public import Proofs.BeeKEM.Security.SelectLevelsRetentionDual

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

open Pairing (Matching Clear)

variable {G : Finset (Coord m q × Coord m q)}

theorem matching_le (ok : Good (Evidence.byLog q h k t) i M)
    (g : Matching (Push k i t c) (touched i t.log) G) :
    G.card ≤ (edits i t c M).card := by
  let J := touched i t.log \ edits i t c M
  have clear : Clear (Push k i t c) J := by
    refine clear_of_eq ok fun a mem ↦ ?_
    obtain ⟨hit,out⟩ := mem_sdiff.mp mem
    exact of_not_not fun ne ↦ out (mem_edits.mpr ⟨hit,ne⟩)
  refine (g.le_sdiff push_trans clear).trans (card_le_card ?_)
  intro a mem
  obtain ⟨hit,out⟩ := mem_sdiff.mp mem
  exact of_not_not fun no ↦ out (mem_sdiff.mpr ⟨hit,no⟩)

theorem optimal_pair (hh : 0 < h) (top : (Evidence.byLog q h k t).optimal.keep i = h)
    (c : Seed m q h) :
    ∃ M G, Good (Evidence.byLog q h k t) i M ∧
      Matching (Push k i t c) (touched i t.log) G ∧ (edits i t c M).card = G.card := by
  obtain ⟨L,_,clear,G,g,eq⟩ := Pairing.dual (p := Push k i t c) (touched i t.log) push_trans
  obtain ⟨M,ok,agree⟩ := (clear_iff hh top).mp clear
  refine ⟨M,G,ok,g,le_antisymm ((card_le_card ?_).trans_eq eq.symm) (matching_le ok g)⟩
  intro a mem
  obtain ⟨hit,ne⟩ := mem_edits.mp mem
  exact mem_sdiff.mpr ⟨hit,fun ha ↦ ne (agree a ha)⟩

def Over (k R : Nat) (i : Slot q) (t : Transcript (User m)) (c : Seed m q h) :=
  ∃ G, Matching (Push k i t c) (touched i t.log) G ∧ G.card = R+1

theorem over_iff (hh : 0 < h) (top : (Evidence.byLog q h k t).optimal.keep i = h) :
    Over k R i t c ↔
      ∀ M, Good (Evidence.byLog q h k t) i M → R < (edits i t c M).card := by
  constructor
  · rintro ⟨G,g,size⟩ M ok
    exact size.ge.trans (matching_le ok g)
  intro all
  obtain ⟨M,G,ok,g,eq⟩ := optimal_pair hh top c
  by_contra no
  exact (all M ok).not_ge (eq.le.trans (Pairing.bounded_iff_no.mpr no G g))

theorem near_iff (hh : 0 < h) (ref : Fin W → Seed m q h) :
    Near ref k R i t ↔ (Evidence.byLog q h k t).optimal.keep i = h ∧
      ∃ a, ¬ Over k R i t (ref a) := by
  constructor
  · intro yes
    have top := yes.full
    obtain ⟨a,M,v,deep,cap,le⟩ := yes
    exact ⟨top,a,fun bad ↦ le.not_gt ((over_iff hh top).mp bad M ⟨v,deep,cap⟩)⟩
  rintro ⟨top,a,no⟩
  obtain ⟨M,G,ok,g,eq⟩ := optimal_pair hh top (ref a)
  exact ⟨a,M,ok.1,ok.2.1,ok.2.2,eq.le.trans (Pairing.bounded_iff_no.mpr no G g)⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Retention
