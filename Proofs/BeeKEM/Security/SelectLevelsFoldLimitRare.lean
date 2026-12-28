module

public import Proofs.BeeKEM.Security.SelectLevelsFoldLimitChance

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

namespace Limit

open Attention (Law mass mass_mono Compares SlowClose SlowSmall OftenSmall Slowly)
open Concentration (Weights miss)

variable {W : Law m} {d : Target.Selectors m q} {e : PublicEvent m}
    {R : Nat → Nat} {a b z k : Nat}

def tail (W : Law m) (d : Target.Selectors m q) (pq : PolyBound q) (R : Nat → Nat) :
    PublicEvent m := fun z ↦ stage W d pq (R z) z

theorem tail_thin (W : Law m) (d : Target.Selectors m q)
    (pq : PolyBound q) (R : Nat → Nat) (le : k ≤ q z+2) :
    Thin W d (R z) z k (tail W d pq R z k) :=
  stage_thin W d pq _ le

def Rare (W : Law m) (d : Target.Selectors m q) (R : Nat → Nat) (p : PublicEvent m) :=
  ∀ z k, k ≤ q z+2 → Thin W d (R z) z k (p z k)

theorem tail_rare (W : Law m) (d : Target.Selectors m q) (pq : PolyBound q) (R : Nat → Nat) :
    Rare W d R (tail W d pq R) :=
  fun _ _ ↦ tail_thin W d pq R

theorem crush {B : Nat → Nat} {f : Nat → Nat → ℝ≥0∞} (grow : Growing R) (pb : PolyBound B)
    (hi : ∀ z k : Nat, (z : ℝ≥0∞)^(R z) * f z k ≤ B z) : UniformSmall f := by
  obtain ⟨b,l,poly⟩ := pb
  apply UniformSmall.iff_accuracy.mpr
  intro a
  obtain ⟨j,high⟩ := grow.2.2 (b+a)
  refine ⟨max 1 (max j l),fun z hz k _ ↦ ?_⟩
  have pos : 1 ≤ z := by omega
  have lo := pow_le_pow_right₀ (by exact_mod_cast pos : (1 : ℝ≥0∞) ≤ z) (high z (by omega))
  have cap : (B z : ℝ≥0∞) ≤ (z : ℝ≥0∞)^b := by exact_mod_cast poly z (by omega)
  refine (ENNReal.mul_le_mul_iff_right (a := (z : ℝ≥0∞)^b)
    (by positivity) (by finiteness)).mp ?_
  rw [mul_one,← mul_assoc,← pow_add]
  exact (mul_le_mul_left lo _).trans ((hi z k).trans cap)

structure Trials (m q : Nat → Nat) where
  seeds : Nat → Nat → Type
  finite : ∀ z k, Fintype (seeds z k)
  live : ∀ z k, Nonempty (seeds z k)
  width : Nat → Nat
  poly : PolyBound width
  table : ∀ z k, seeds z k → Fin (width z) → Storage.Table (m z) (q z)

attribute [instance] Trials.finite Trials.live

def lucky (D : Trials m q) (d : Target.Selectors m q) (u L : Nat → Nat) (p : PublicEvent m) :
    PublicEvent m := fun z k t ↦ p z k t ∧
  Fintype.card (D.seeds z k) ≤ L z * (chances d (u z) z k (D.table z k) t).card

theorem Rare.random {p : PublicEvent m} (ok : Rare W d R p) (grow : Growing R)
    (D : Trials m q) (pL : PolyBound L) {u : Nat → Nat} (le : ∀ z, u z ≤ R z) :
    UniformSmall (mass q W (lucky D d u L p)) := by
  apply crush grow (pL.mul D.poly)
  intro z k
  exact (ok z _ (clipped_le q z k)).random (le z) (D.table z _) (L z)

end Limit

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
