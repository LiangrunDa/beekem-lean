module

public import Proofs.BeeKEM.Security.SelectLevelsSweepDiffuse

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
variable {R U : Nat → Nat} {a b : Nat}

theorem Diffuse.inter_fixed (ok : Diffuse W d p) (all : Admission.Fixed d r) :
    UniformSmall (mass q W (fun z k t ↦ p z k t ∧ r z k t)) := by
  obtain ⟨C,hit⟩ := all
  exact (ok.sub (fun _ _ _ yes ↦ yes.1)).fixed
    ⟨C,fun z k pos le t need ↦ hit z k pos le t ⟨need.1.2,need.2⟩⟩

theorem fixed_single (d : Target.Selectors m q) (c : Single m q) :
    Admission.Fixed d (fun z k ↦ serves d z k (c z k)) :=
  ⟨⟨_,PolyBound.const 1,fun z k _ ↦ c z k⟩,fun _ _ _ _ _ need ↦ ⟨0,need.1⟩⟩

theorem diffuse_iff (pm : PolyBound m) (pq : PolyBound q)
    (sub : ∀ z k t, p z k t → eligible d z k t) :
    Diffuse W d p ↔ ∀ r : PublicEvent m, Admission.Common d r →
      UniformSmall (mass q W (fun z k t ↦ p z k t ∧ r z k t)) := by
  refine ⟨fun ok _ yes ↦ ok.restrict pm pq yes,fun all ↦ ⟨sub,fun c ↦ ?_⟩⟩
  exact all _ ((Admission.common_iff pm pq).mpr (fixed_single d c))

theorem Diffuse.inside_slow (ok : Diffuse W d p) :
    ∃ U, Growing U ∧ ∀ R : Nat → Nat, (∀ z, R z ≤ U z) →
      UniformSmall (mass q W (fun z k t ↦ p z k t ∧ ¬ remaining W d R z k t)) := by
  let f := fun n ↦ mass q W (fun z k t ↦ p z k t ∧ ¬missed d (sweep W d n) z k t)
  have small : ∀ n, UniformSmall (f n) :=
    fun n ↦ ok.inter_fixed (fixed_not_missed d (sweep W d n))
  obtain ⟨U,rise,all⟩ := slow_limit
    (fun n z k ↦ ∑ b ∈ Finset.range (n+1), f b z k)
    (fun n ↦ small_sum (f := f) _ fun b _ ↦ small b)
  refine ⟨U,rise,fun R le ↦ all.mono fun z k _ ↦ ?_⟩
  exact Finset.single_le_sum (f := fun b ↦ f b z k) (fun _ _ ↦ bot_le)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le (le z)))

end Attention

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
