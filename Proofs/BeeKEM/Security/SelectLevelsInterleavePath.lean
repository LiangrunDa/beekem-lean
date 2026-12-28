module

public import Proofs.BeeKEM.Security.SelectLevelsInterleaveExact

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Interleave

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset Links TracePlan
open Lineage (altitude)
open Replay.Mixed (Seed encode)

variable {a b c : Address m q h} {hh : 0 < h} {k l : Nat} {i j : Slot q}
    {t : Transcript (User m)} {C D : Set (Evidence m q h)} {E : Evidence m q h}
    {M : Profile m q} {p : Names.Region m}

variable {G : Net m q h}

theorem enlarge (sub : C ⊆ D) (path : (unionGraph C).Reach a b) : (unionGraph D).Reach a b := by
  induction path with
  | refl => exact .refl
  | tail _ link ih =>
    obtain ⟨F,mem,yes⟩ := link
    exact ih.tail ⟨F,sub mem,yes⟩

theorem path_subset (ok : Good C) (path : (unionGraph C).Reach a b) :
    ∃ W : Finset (Evidence m q h), (↑W : Set (Evidence m q h)) ⊆ C ∧
      W.card + rank b ≤ rank a ∧ W.card + altitude b ≤ altitude a ∧
      (unionGraph W).Reach a b := by
  classical
  induction path with
  | refl => exact ⟨∅,by simp,by simp,by simp,.refl⟩
  | @tail b c _ link ih =>
    obtain ⟨E,mem,e⟩ := link
    obtain ⟨W,sub,one,two,keep⟩ := ih
    have small := card_insert_le E W
    have older : rank c < rank b := e.1
    have lower := (ok E mem).2.1 _ _ e
    have ext : (↑W : Set (Evidence m q h)) ⊆ (↑(insert E W) : Set (Evidence m q h)) :=
      subset_insert _ _
    refine ⟨insert E W,?_,by omega,by omega,?_⟩
    · intro F hF
      rcases mem_insert.mp hF with eq|hF
      · exact eq.symm ▸ mem
      exact sub hF
    exact (enlarge ext keep).tail ⟨E,mem_insert_self ..,e⟩

theorem obstruction (ok : Good C) (bad : ¬(unionGraph C).Open a) :
    ∃ W : Finset (Evidence m q h), (↑W : Set (Evidence m q h)) ⊆ C ∧
      W.card ≤ min (rank a + 1) (altitude a + 1) ∧ ¬(unionGraph W).Open a := by
  classical
  unfold Net.Open at bad
  push Not at bad
  obtain ⟨b,path,E,mem,stop⟩ := bad
  obtain ⟨W,sub,one,two,keep⟩ := path_subset ok path
  have small := card_insert_le E W
  refine ⟨insert E W,?_,by omega,fun free ↦ free b ?_ ⟨E,mem_insert_self ..,stop⟩⟩
  · intro F hF
    rcases mem_insert.mp hF with eq|hF
    · exact eq.symm ▸ mem
    exact sub hF
  exact enlarge (show (↑W : Set (Evidence m q h)) ⊆ (↑(insert E W) : Set (Evidence m q h)) from
    subset_insert _ _) keep

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Interleave
