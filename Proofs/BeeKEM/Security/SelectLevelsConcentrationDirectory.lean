module

public import Proofs.BeeKEM.Security.SelectLevelsConcentrationEvents

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (clipped clipped_le clipped_pos)
open Varying (height poly_height)

namespace Attention

open Concentration
open Replay.Mixed (Seed encode)

variable {d : Target.Selectors m q} {W : Law m} {C : References m q} {p r : PublicEvent m}

theorem Local.directories (ok : Local W d) : Directories W d := by
  intro a
  obtain ⟨b,l,step⟩ := ok a
  let N := fun z : Nat ↦ 2*z^b+1
  have poly : PolyBound N :=
    ((PolyBound.const 2).mul (show PolyBound (fun z ↦ z^b) from ⟨b,0,fun _ _ ↦ le_rfl⟩)).add
      (PolyBound.const 1)
  have ex (z k : Nat) : ∃ c : Fin (N z) → Seed (m z) (q z) (height q z),
      l ≤ z → 1 ≤ k → k ≤ q z+2 → (↑(z^a : Nat) : ℝ≥0∞) *
        (W z k).value (miss (eligible d z k) (serves d z k) c) ≤ 1 := by
    by_cases yes : l ≤ z ∧ 1 ≤ k ∧ k ≤ q z+2
    · obtain ⟨c,hit⟩ := (step z yes.1 k yes.2.1 yes.2.2).directory
      exact ⟨c,fun _ _ _ ↦ hit⟩
    exact ⟨fun _ ↦ Replay.Nearby.blank ..,fun start pos le ↦ (yes ⟨start,pos,le⟩).elim⟩
  choose c he using ex
  refine ⟨⟨N,poly,c⟩,l,fun z hz k pos ↦ ?_⟩
  rw [← Nat.cast_pow]
  exact he z _ hz (clipped_pos q z pos) (clipped_le q z k)

theorem fixed_not_missed (d : Target.Selectors m q) (C : References m q) :
    Admission.Fixed d (exceptFor (missed d C)) := by
  refine ⟨C,?_⟩
  rintro z k _ _ t ⟨ok,need⟩
  by_contra no
  exact ok ⟨⟨trivial,need⟩,fun a hit ↦ no ⟨a,hit⟩⟩

variable (pm : PolyBound m) (pq : PolyBound q)
include pm pq

theorem Directories.precise (ok : Directories W d) : Precise W d := by
  intro a
  obtain ⟨C,small⟩ := ok a
  refine ⟨_,(Admission.common_iff pm pq).mpr (fixed_not_missed d C),small.mono ?_⟩
  exact mass_mono fun _ _ _ _ _ no ↦ not_not.mp no

theorem Precise.directories (ok : Precise W d) : Directories W d := by
  intro a
  obtain ⟨p,yes,small⟩ := ok a
  obtain ⟨C,hit⟩ := (Admission.common_iff pm pq).mp yes
  refine ⟨C,small.mono (mass_mono ?_)⟩
  rintro z k hk le t ⟨⟨_,need⟩,none⟩ good
  obtain ⟨j,serve⟩ := hit z k hk le t ⟨good,need⟩
  exact none j serve

theorem precise_iff : Precise W d ↔ Directories W d :=
  ⟨Precise.directories pm pq,Directories.precise pm pq⟩

end Attention

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
