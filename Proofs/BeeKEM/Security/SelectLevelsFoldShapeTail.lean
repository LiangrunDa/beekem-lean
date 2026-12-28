module

public import Proofs.BeeKEM.Security.SelectLevelsFoldShapeGroup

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

namespace ByRequest

open Phase.Private.Window
open Cost (Tick ViewBound scanBound scan_poly)
open Survives.Position (record)
open Survives.Focus (atSlot)
open Padded.Direct.Multiple (FlexTest RawTest)

variable {s : Schedule q} {B : Policies.Rules m q}
    {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}
    {z k : Nat}

namespace Static

open Policies.Reach (Solo)
open Share.Paid (constant)
open Folded

namespace Shape

open Native
open Cuts (Full price)

def High (J : Curve m q) :=
  ∀ a : Nat, ∃ N, ∀ z ≥ N, ∀ x, J z = some x → z^a < bill x

def tail (x : Profile m q) (R : Nat → Nat) : Curve m q :=
  fun z ↦ if z^(R z) < bill (x z) then some (x z) else none

theorem high (x : Profile m q) {R : Nat → Nat} (grow : Growing R) : High (tail x R) := by
  intro a
  obtain ⟨l,late⟩ := grow.2.2 a
  refine ⟨max l 1,fun z hz y eq ↦ ?_⟩
  unfold tail at eq
  split at eq
  · rename_i big
    rw [← Option.some.inj eq]
    exact lt_of_le_of_lt (Nat.pow_le_pow_right (max_le_iff.mp hz).2
      (late z (max_le_iff.mp hz).1)) big
  contradiction

theorem cut (p : Nat → ℝ≥0∞) (f : Nat → Nat)
    (low : ∀ b : Nat, Negligible fun z ↦ if f z ≤ z^b then p z else 0)
    (high : ∀ R : Nat → Nat, Growing R →
      Negligible fun z ↦ if z^(R z) < f z then p z else 0) : Negligible p := by
  obtain ⟨R,grow,small⟩ := Family.slow_limit
    (fun b z _ ↦ if f z ≤ z^b then p z else 0)
    (fun b ↦ ⟨_,low b,fun _ _ _ ↦ le_rfl⟩)
  have first := small.schedule (fun _ ↦ 1) (fun _ ↦ le_rfl)
  refine (first.add (high R grow)).mono fun z ↦ ?_
  by_cases h : f z ≤ z^(R z)
  · simp only [ite_eq_left h,ite_eq_right (not_lt.mpr h),add_zero,le_refl]
  simp only [ite_eq_right h,ite_eq_left (lt_of_not_ge h),zero_add,le_refl]

end Shape

end Static

end ByRequest

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
