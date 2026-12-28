module

public import Proofs.BeeKEM.Security.SelectLevelsConcentrationDiagonal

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

theorem Detectable.isLocal (yes : Detectable W d) : Local W d := by
  by_contra no
  obtain ⟨a,Z,hz⟩ := thin_sequence no
  obtain ⟨p,diag⟩ := diagonal (a := a) (Z := Z) fun b ↦ (hz b).2
  exact diag.large (fun b ↦ (hz b).1) (yes p diag.sub diag.small)

theorem detectable_iff_local : Detectable W d ↔ Local W d :=
  ⟨Detectable.isLocal,Local.detectable⟩

theorem detectable_iff : Detectable W d ↔ Directories W d :=
  ⟨fun yes ↦ yes.isLocal.directories,Directories.detectable⟩

theorem detectable_witness : Detectable W d ↔
    ∀ p : PublicEvent m, (∀ z k t, p z k t → eligible d z k t) →
      ¬ UniformSmall (mass q W p) →
        ∃ c : Single m q, ¬ UniformSmall (mass q W (captured d p c)) := by
  constructor
  · intro yes p sub big
    by_contra! none
    exact big (yes p sub none)
  intro yes p sub none
  by_contra big
  obtain ⟨c,no⟩ := yes p sub big
  exact no (none c)

theorem detectable_precise (pm : PolyBound m) (pq : PolyBound q) :
    Detectable W d ↔ Precise W d :=
  detectable_iff.trans (precise_iff pm pq).symm

end Attention

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
