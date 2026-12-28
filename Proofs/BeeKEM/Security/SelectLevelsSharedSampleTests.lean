module

public import Proofs.BeeKEM.Security.SelectLevelsSharedSampleRare

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.SharedSample

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Replay.Mixed (Seed encode)
open Empirical (either measurable_either either_le)
open Concentration (both)

variable {Ω I X : Type} {v : Bool → Ω → X} {p : X → Prop} {k r N : Nat}

variable {hh : 0 < h} {i : Slot q} {p : Transcript (User m) → Prop}
    {v : Bool → Ω → Transcript (User m)}

def serves (h k : Nat) (i : Slot q) (c : Seed m q h) (t : Transcript (User m)) :=
  (Evidence.byLog q h k t).Valid (encode i c)

def region (v : Bool → Ω → Transcript (User m)) (k : Nat) (x : Fin N → Ω)
    (b : Fin N → Bool) : Names.Region m :=
  fun l t ↦ l = k ∧ ∃ j, v (b j) (x j) = t

theorem region_real (ok : Empirical.Legal hh k i p) {x : Fin N → Ω} {b : Fin N → Bool}
    (yes : ∀ j, p (v (b j) (x j))) : Names.Real hh i (region v k x b) := by
  rintro _ _ ⟨rfl,j,rfl⟩
  exact ok _ (yes j)

theorem share_iff (x : Fin N → Ω) :
    x ∈ compatible v n p (serves h k i) N ↔
      ∃ b : Fin N → Bool, (∀ j, n ≠ 0 ∧ p (v (b j) (x j))) ∧
        Names.Joint h i (region v k x b) := by
  rw [compatible_iff]
  constructor
  · rintro ⟨c,all⟩
    choose b good using fun j ↦ (all j).2
    refine ⟨b,fun j ↦ ⟨(all j).1,(good j).1⟩,c,?_⟩
    rintro _ _ ⟨rfl,j,rfl⟩
    exact (good j).2
  rintro ⟨b,good,c,all⟩
  exact ⟨c,fun j ↦ ⟨(good j).1,b j,(good j).2,all k _ ⟨rfl,j,rfl⟩⟩⟩

theorem tests_iff (ok : Empirical.Legal hh k i p) (x : Fin N → Ω) :
    x ∈ compatible v n p (serves h k i) N ↔
      ∃ b : Fin N → Bool, (∀ j, n ≠ 0 ∧ p (v (b j) (x j))) ∧
        Interleave.Tests h i (region v k x b) (Interleave.amount h i i.val) := by
  rw [share_iff]
  exact exists_congr fun b ↦ and_congr_right fun valid ↦
    Interleave.small_batches (region_real ok (x := x) (b := b) (fun j ↦ (valid j).2))

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.SharedSample
