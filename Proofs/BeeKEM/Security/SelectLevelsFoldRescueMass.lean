module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRescueMenu

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (Program Programs clipped clipped_le clipped_pos)
open Levels.Online
open Phase.Learning.Meter (Generator)

open Varying (height poly_height)
open Registration
open Phase.Private.Binary.Universal (freeze freeze_raw freeze_flex)
open Phase.Private.Window.Sampler.Bucket (half)
open Family.Policies

variable {r : Nat → Nat}

open Pinned (Schedule)
open Pinned.Ancestry (Tokens)
open Spot (component variation Score Additive)
open FinalTests (event)

open Forecast (expanded longer upper)
open Storage (Screens)
open Agreement

namespace Transfer

open Survives (Safe Fixed)
open Phase.Private.Window
variable {D : Condition m q} {s : Schedule q}
    {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}
    {z k : Nat}

open Survives.Position (record)
open Cost (Tick ViewBound scanBound scan_poly)

variable {E : Condition m q} {u v : Many.Test m q}

namespace Supported

open Storage.Many (Follows follows)

namespace UniformTests

namespace Certificates

namespace Local

open Wide.Select.Meter (Classifier)

variable {M Q n c : Nat} {F H : EndFilter.Test (User M)} {part : Partition M Q n}
    {g : Score m} {δ : ℝ≥0∞}

namespace Recovery

open Attention (Law mass)
open ByRequest
open Share (Point weighted Thin)
open Finset
variable {W : Law m} {R : Nat → Nat} {d : Nat} {ε : Nat → ℝ≥0∞}

def Strict (W : Law m) (pq : PolyBound q) (z k d : Nat) (δ : ℝ≥0∞) :=
  ∀ B : Menu (m z) (q z) (z^d),
    (W z k).value (fun t ↦ ∃ p, rescues (pending W pq z k d) B k (p,t)) ≤ δ

def Minimum (W : Law m) (pq : PolyBound q) (z k d : Nat) (δ : ℝ≥0∞) :=
  ∀ (B : Menu (m z) (q z) (z^d)) (p : Transcript (User (m z)) → Prop),
    (W z k).value (fun t ↦ p t ∧ residual W pq z k d t) ≤
      (W z k).value (fun t ↦ p t ∧ missed B (Varying.positive q z) k t) + δ

variable {pq : PolyBound q}

theorem Strict.minimum (ok : Strict W pq z k d δ) : Minimum W pq z k d δ := by
  intro B p
  rw [(W z k).split (fun t ↦ p t ∧ residual W pq z k d t) (missed B (Varying.positive q z) k)]
  exact add_le_add ((W z k).mono (fun _ yes ↦ ⟨yes.1.1,yes.2⟩))
    (((W z k).mono (fun t yes ↦ recovers W pq z k d B yes.1.2 yes.2)).trans (ok B))

noncomputable def most (W : Law m) (pq : PolyBound q) (z k d : Nat) :=
  ⨆ B : Menu (m z) (q z) (z^d),
    (W z k).value fun t ↦ ∃ p, rescues (pending W pq z k d) B k (p,t)

theorem bound (W : Law m) (pq : PolyBound q) (z k d : Nat) :
    (z : ℝ≥0∞)^d * most W pq z k d ≤ (q z+1 : Nat) := by
  rw [most,ENNReal.mul_iSup]
  exact iSup_le (per_record (pending_thin W pq z k d))

theorem uniform (W : Law m) (pq : PolyBound q) (grow : Growing R) :
    ∃ ε, Negligible ε ∧ ∀ z k, 1 ≤ k → ∀ d, R z ≤ d →
      Strict W pq z k d (ε z) ∧ Minimum W pq z k d (ε z) := by
  let all := fun z k ↦ ⨆ d : {d // R z ≤ d}, most W pq z k d.val
  have small : UniformSmall all := by
    apply Limit.crush grow (pq.add (PolyBound.const 2))
    intro z k
    unfold all
    rw [ENNReal.mul_iSup]
    refine iSup_le fun d ↦ ?_
    by_cases pos : 1 ≤ z
    · have le := pow_le_pow_right₀ (by exact_mod_cast pos : (1 : ℝ≥0∞) ≤ z) d.property
      exact (mul_le_mul_left le _).trans ((bound W pq z k d.val).trans (by exact_mod_cast Nat.le_succ (q z+1)))
    have zero : z = 0 := by omega
    subst z
    have few : most W pq 0 k d.val ≤ 2 := iSup_le fun _ ↦ (W 0 k).bound _
    have base := grow.2.1 0
    have eq := Nat.eq_zero_of_le_zero base
    rw [show ((0 : Nat) : ℝ≥0∞)^(R 0) = 1 by rw [eq,pow_zero],one_mul]
    exact few.trans (by exact_mod_cast Nat.le_add_left 2 (q 0))
  obtain ⟨ε,thin,hi⟩ := small
  refine ⟨ε,thin,fun z k pos d le ↦ ?_⟩
  have good : Strict W pq z k d (ε z) := by
    intro B
    refine le_trans ?_ (hi z k pos)
    refine le_trans ?_ (le_iSup (fun e : {e // R z ≤ e} ↦ most W pq z k e.val) ⟨d,le⟩)
    exact le_iSup (fun D : Menu (m z) (q z) (z^d) ↦ (W z k).value fun t ↦
      ∃ p, rescues (pending W pq z k d) D k (p,t)) B
  exact ⟨good,good.minimum⟩

end Recovery

end Local

end Certificates

end UniformTests

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
