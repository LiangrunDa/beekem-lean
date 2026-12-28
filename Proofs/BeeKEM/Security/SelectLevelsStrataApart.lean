module

public import Proofs.BeeKEM.Security.SelectLevelsStrata

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Strata

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Neighborhood (Coord)
open Replay.Mixed (Seed)
open Replay.Nearby (Near pending)
open TracePlan (required)
open Cover (touched)
open Levels.Retention (forced Graded level want Good)
open LeafChoice (blocked)

variable {t : Transcript (User m)} {i j u : Slot q} {x : User m}
    {k R W d : Nat} {hh : 0 < h} {M N : Profile m q}

open Levels.Retention.Pairing (Matching Clear)
open TracePlan (Contains)

variable {S : Finset (Slot q)} {G : Finset (Slot q × Slot q)}

def apart (M N : Profile m q) (j u : Slot q) := N.keep u < M.keep j

theorem apart_trans (le : Contains N M) {a b c : Slot q}
    (ab : apart M N a b) (bc : apart M N b c) : apart M N a c :=
  bc.trans ((le.2 b).trans_lt ab)

theorem common (cap : ∀ j, M.keep j ≤ h) (clear : Clear (apart M N) S) :
    ∃ d ≤ h, ∀ j ∈ S, M.keep j ≤ d ∧ d ≤ N.keep j := by
  refine ⟨S.sup M.keep,Finset.sup_le fun j _ ↦ cap j,?_⟩
  intro j hj
  exact ⟨le_sup (f := M.keep) hj,Finset.sup_le fun u hu ↦ le_of_not_gt (clear u hu j hj)⟩

theorem apart_le (le : Contains N M) (d : Nat) (g : Matching (apart M N) S G) :
    G.card ≤ (outside S M N d).card := by
  have bound := g.cover (S.filter fun j ↦ d < M.keep j)
    (S.filter fun j ↦ N.keep j < d) (by
      intro j hj u hu edge
      by_cases high : d < M.keep j
      · exact .inl (mem_filter.mpr ⟨hj,high⟩)
      exact .inr (mem_filter.mpr ⟨hu,edge.trans_le (not_lt.mp high)⟩))
  exact bound.trans (by
    rw [← card_union_of_disjoint (by
      apply disjoint_left.mpr
      intro j lj rj
      exact ((mem_filter.mp lj).2.trans_le (le.2 j)).not_ge (mem_filter.mp rj).2.le)]
    exact card_le_card fun j mem ↦ by
      rcases mem_union.mp mem with left|right
      · exact mem_filter.mpr ⟨(mem_filter.mp left).1,.inl (mem_filter.mp left).2⟩
      exact mem_filter.mpr ⟨(mem_filter.mp right).1,.inr (mem_filter.mp right).2⟩)

theorem best_height (S : Finset (Slot q)) (cap : ∀ j, M.keep j ≤ h) (le : Contains N M) :
    ∃ d ≤ h, ∃ G, Matching (apart M N) S G ∧ (outside S M N d).card = G.card := by
  obtain ⟨L,_,clear,G,g,size⟩ := Retention.Pairing.dual (p := apart M N) S (apart_trans le)
  obtain ⟨d,small,inside⟩ := common cap clear
  refine ⟨d,small,G,g,le_antisymm ((card_le_card ?_).trans_eq size.symm) (apart_le le d g)⟩
  intro j mem
  obtain ⟨hit,no⟩ := outside_iff.mp mem
  refine mem_sdiff.mpr ⟨hit,fun yes ↦ ?_⟩
  obtain ⟨lo,hi⟩ := inside j yes
  exact no.elim lo.not_gt hi.not_gt

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Strata
