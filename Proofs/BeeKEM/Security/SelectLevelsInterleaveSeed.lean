module

public import Proofs.BeeKEM.Security.SelectLevelsInterleaveDepth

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

def advice (h : Nat) (M : Profile m q) : Seed m q h :=
  (M.initial,fun j ↦ ⟨min (M.keep j) h,Nat.lt_succ_of_le (min_le_right ..)⟩)

theorem encode_eq (deep : h ≤ M.keep i) :
    encode i (advice h M) = Evidence.trim h i M := by
  suffices row : ∀ j, (encode i (advice h M)).keep j = (Evidence.trim h i M).keep j from
    Contains.eq ⟨fun _ on ↦ on,fun j ↦ (row j).ge⟩ ⟨fun _ on ↦ on,fun j ↦ (row j).le⟩
  intro j
  simp only [encode,advice,Evidence.trim]
  by_cases eq : j = i
  · subst j
    simp only [ite_eq_left,le_refl,min_eq_right deep]
  simp only [le_iff_lt_or_eq,eq,or_false,ite_false]

noncomputable def Net.seed (G : Net m q h) (hh : 0 < h) (i : Slot q) :=
  advice h (G.table (Links.root hh i))

theorem Net.works (ok : G.Open (Links.root hh i)) (mem : G.Covers E) :
    E.Valid (encode i (G.seed hh i)) := by
  rw [Net.seed,encode_eq (G.deep hh i).ge]
  exact (Net.valid ok mem).trim i

theorem joint_pool : Names.Joint h i p ↔ Evidence.Joint (pool q h p) i := by
  constructor
  · rintro ⟨x,all⟩
    refine ⟨_,(Replay.Mixed.deep i x).ge,?_⟩
    rintro _ ⟨k,t,mem,rfl⟩
    exact all k t mem
  rintro ⟨M,deep,all⟩
  refine ⟨advice h M,fun k t mem ↦ ?_⟩
  rw [encode_eq deep]
  exact (all _ ⟨k,t,mem,rfl⟩).trim i

theorem no_path (real : Names.Real hh i p) :
    Names.Joint h i p ↔ (unionGraph (pool q h p)).Open (Links.root hh i) :=
  joint_pool.trans (joint_iff hh (pool_good real))

theorem usable (real : Names.Real hh i p) (yes : Names.Joint h i p) (mem : p k t) :
    (Evidence.byLog q h k t).Valid (encode i ((unionGraph (pool q h p)).seed hh i)) :=
  Net.works ((no_path real).mp yes) (covers ⟨k,t,mem,rfl⟩)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Interleave
