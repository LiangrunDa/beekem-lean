module

public import Proofs.BeeKEM.Security.SelectLevelsSweepTable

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

def Diffuse (W : Law m) (d : Target.Selectors m q) (p : PublicEvent m) :=
  (∀ z k t, p z k t → eligible d z k t) ∧
    ∀ c : Single m q, UniformSmall (mass q W (captured d p c))

theorem diffuse_remaining (W : Law m) (d : Target.Selectors m q) (rise : Growing R) :
    Diffuse W d (remaining W d R) := by
  refine ⟨remaining_sub W d R,fun c ↦ UniformSmall.iff_accuracy.mpr fun a ↦ ?_⟩
  obtain ⟨l,late⟩ := rise.2.2 a
  refine ⟨max 1 l,fun z hz k _ ↦ ?_⟩
  obtain ⟨one,start⟩ := max_le_iff.mp hz
  have pow := pow_le_pow_right₀ (by exact_mod_cast one : (1 : ℝ≥0∞) ≤ z) (late z start)
  exact (mul_le_mul_left pow _).trans (incremental W d R c z k)

theorem Diffuse.sub (ok : Diffuse W d p) (sub : ∀ z k t, r z k t → p z k t) :
    Diffuse W d r :=
  ⟨fun z k t yes ↦ ok.1 z k t (sub z k t yes),fun c ↦ (ok.2 c).mono (mass_mono
    fun z k _ _ t yes ↦ ⟨sub z k t yes.1,yes.2⟩)⟩

theorem Diffuse.fixed (ok : Diffuse W d p) (all : Admission.Fixed d p) :
    UniformSmall (mass q W p) := by
  obtain ⟨c,hi⟩ := dominant W d p
  obtain ⟨C,cover⟩ := all
  refine ((ok.2 c).mul_poly C.poly).mono fun z k pos ↦ ?_
  let j := clipped q z k
  have no : miss (p z j) (serves d z j) (C.table z j) = fun _ ↦ False := by
    funext t
    apply propext
    refine iff_false_intro fun lost ↦ ?_
    obtain ⟨a,hit⟩ := cover z j (clipped_pos q z pos) (clipped_le q z k) t
      ⟨lost.1,(ok.1 z j t lost.1).2⟩
    exact lost.2 a hit
  have bound := (W z j).directory_le (serves d z j) (p z j) (C.table z j) (hi z j)
  rw [no,(W z j).empty,zero_add] at bound
  exact bound

theorem Diffuse.restrict (ok : Diffuse W d p) (pm : PolyBound m) (pq : PolyBound q)
    (common : Admission.Common d r) :
    UniformSmall (mass q W (fun z k t ↦ p z k t ∧ r z k t)) := by
  refine (ok.sub (fun _ _ _ yes ↦ yes.1)).fixed ?_
  obtain ⟨C,cover⟩ := (Admission.common_iff pm pq).mp common
  exact ⟨C,fun z k pos le t need ↦ cover z k pos le t ⟨need.1.2,need.2⟩⟩

end Attention

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
