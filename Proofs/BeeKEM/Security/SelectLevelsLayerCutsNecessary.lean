module

public import Proofs.BeeKEM.Security.SelectLevelsLayerCutsJoint

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.LayerCuts

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Replay.Mixed (Seed encode)
open Levels.Retention (level want Good)
open RowBox (roof)
open Cover (touched)
open TracePlan (required)
open Names (mandatory)
open LeafChoice (blocked)

variable {i j : Slot q} {t : Transcript (User m)} {hh : 0 < h}
    {k L B R : Nat} {E : Evidence m q h} {M N : Profile m q}
    {T : Finset (Slot q)} {f : Slot q → Nat} {v : Stack q h} {d : Fin h}
    {A : Finset (User m)}

variable {α : Type} [Fintype α] {F : α → Seed m q h} {u : α}

def namesOf (F : α → Seed m q h) (u : α) :=
  univ.filter fun b ↦ (F u).1 b = true

def rowsOf (F : α → Seed m q h) (u : α) :=
  univ.filter fun j ↦ 0 < ((F u).2 j).val

def invariant (F : α → Seed m q h) := joint (namesOf F) (rowsOf F)

theorem invariant_seed (m q h : Nat) : invariant (seed (m := m) (q := q) (h := h)) := by
  intro σ τ
  obtain ⟨f,inj,eq⟩ := pick_symmetric m σ
  obtain ⟨g,mono,row⟩ := positive_symmetric q h τ
  refine ⟨fun u ↦ (f u.1,g u.2),fun _ _ same ↦ Prod.ext (inj (Prod.mk.inj same).1)
    (mono (Prod.mk.inj same).2),?_,fun u j ↦ row u.2 j⟩
  intro u x
  simpa only [namesOf,mem_filter,mem_univ,true_and,seed,Names.mask,decide_eq_true_eq]
    using eq u.1 x

noncomputable def sampleSet (F : α → Seed m q h) (k : Nat) (i : Slot q) (t : Transcript (User m)) :=
  Density.accepted F (Density.index (Evidence.byLog q h k t) i (touched i t.log) 0)

local notation "M₀" => required hh i t
local notation "D" => Evidence.byLog q h k t
local notation "T₀" => rows i t

theorem accepted_iff (run : Replay.RealLog q hh k t) :
    u ∈ sampleSet F k i t ↔ (D).Valid (encode i (F u)) :=
  Density.mem_accepted.trans (Density.accept_iff.trans (Density.serves_zero run))

theorem picked (good : Good (D) i (M₀)) (ok : (D).Valid (encode i (F u))) :
    u ∈ traces (namesOf F) (rowsOf F) (must (M₀) ∪ avoid (D))
      (active (T₀) (M₀) ∪ refused (T₀) (D)) (must (M₀),active (T₀) (M₀)) := by
  have le := TracePlan.least_required hh ok (Replay.Mixed.deep i (F u)).ge
  have agree := (Density.encode_own i t (F u)).2
  apply mem_traces.mpr
  refine Prod.ext ((Separator.of_inter (apart good)).mpr ?_)
    ((Separator.of_inter (active_free good)).mpr ?_)
  · refine ⟨fun b mem ↦ mem_filter.mpr ⟨mem_univ _, le.1 b (mem_must.mp mem)⟩,
      disjoint_left.mpr fun b on off ↦ ?_⟩
    exact Bool.noConfusion ((ok.1 b (mem_filter.mp on).2).symm.trans (mem_avoid.mp off))
  constructor
  · intro j mem
    obtain ⟨live,pos⟩ := mem_filter.mp mem
    exact mem_filter.mpr ⟨mem_univ _,(pos.trans_le (le.2 j)).trans_le (agree j live).ge⟩
  apply disjoint_left.mpr
  intro j on off
  obtain ⟨live,no⟩ := mem_filter.mp off
  have hi : 0 < (encode i (F u)).keep j := (mem_filter.mp on).2.trans_le (agree j live).le
  exact Bool.noConfusion (((ok.2 j).1 hi).symm.trans no)

def charge (hh : 0 < h) (k : Nat) (i : Slot q) (t : Transcript (User m)) :=
  dual (Evidence.byLog q h k t) (rows i t) (required hh i t)

theorem necessary (sym : invariant F) (run : Replay.RealLog q hh k t) :
    charge hh k i t * (sampleSet F k i t).card ≤ Fintype.card α := by
  by_cases live : (sampleSet F k i t).Nonempty
  · obtain ⟨a,mem⟩ := live
    have ok := (accepted_iff run).mp mem
    have good := Retention.mandatory hh (TracePlan.full_of_valid ok (Replay.Mixed.deep i (F a)).ge)
    refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_))
      (joint_bound sym (apart good) (active_free (T := rows i t) good))
    exact fun _ hit ↦ picked good ((accepted_iff run).mp hit)
  simp [not_nonempty_iff_eq_empty.mp live]

theorem dense_le [Nonempty α] (sym : invariant F) (run : Replay.RealLog q hh k t)
    (yes : Density.Dense F B k 0 i t) : charge hh k i t ≤ B := by
  have le : Fintype.card α ≤ B * (sampleSet F k i t).card := yes
  have pos := Nat.pos_of_mul_pos_left (Fintype.card_pos.trans_le le)
  exact (Nat.mul_le_mul_right_iff pos).mp ((necessary sym run).trans le)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.LayerCuts
