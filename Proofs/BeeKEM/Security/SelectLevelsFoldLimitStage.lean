module

public import Proofs.BeeKEM.Security.SelectLevelsFoldLimitJoin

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

def Near (d : Target.Selectors m q) (b z k : Nat) (B : Storage.Table (m z) (q z))
    (t : Transcript (User (m z))) : Prop :=
  (Storage.defects B k (d z).2.2.1 t).card ≤ b

def Thin (W : Law m) (d : Target.Selectors m q) (b z k : Nat)
    (p : Transcript (User (m z)) → Prop) :=
  ∀ B, (z : ℝ≥0∞)^b * (W z k).value (fun t ↦ p t ∧ Near d b z k B t) ≤ 1

theorem power (b : Nat) : PolyBound (fun z : Nat ↦ z^b) := ⟨b,0,fun _ _ ↦ le_rfl⟩

theorem thinning (W : Law m) (d : Target.Selectors m q) (pq : PolyBound q) (b : Nat) :
    ∃ D : Library m q, D.size = (fun z ↦ (q z+3)*(2*z^b+1)) ∧
      ∀ z k, k ≤ q z+2 → Thin W d b z k (D.distant (fun _ ↦ b) d z k) := by
  choose B ok using fun z k ↦ (W z k).exhaust (Screen.Accept k (d z).2.2.1.val)
    (Near d b z k) (z^b)
  let D : Library m q := {
    size := fun z ↦ (q z+3)*(2*z^b+1)
    poly := (pq.add (PolyBound.const 3)).mul
      (((PolyBound.const 2).mul (power b)).add (PolyBound.const 1))
    entry := fun z a ↦
      let j : Fin (q z+3) × Fin (2*z^b+1) := finProdFinEquiv.symm a
      B z j.1.val j.2 }
  refine ⟨D,rfl,fun z k le c ↦ ?_⟩
  rw [← Nat.cast_pow]
  refine (mul_le_mul_right ((W z k).mono ?_) _).trans (ok z k c)
  rintro t ⟨⟨yes,far⟩,hit⟩
  refine ⟨⟨yes,fun j near ↦ ?_⟩,hit⟩
  let v : Fin (q z+3) := ⟨k,Nat.lt_succ_of_le le⟩
  have high := far (finProdFinEquiv (v,j))
  simp only [D,Equiv.symm_apply_apply,v] at high
  exact high.not_ge near

noncomputable def base (W : Law m) (d : Target.Selectors m q) (pq : PolyBound q) (b : Nat) :=
  (thinning W d pq b).choose

def stage (W : Law m) (d : Target.Selectors m q) (pq : PolyBound q) (b : Nat) : PublicEvent m :=
  fun z k t ↦ (base W d pq b).distant (fun _ ↦ b) d z k t ∧
    apart b (fun z ↦ z^b) (fun z ↦ z^b) d z k t

theorem implement (W : Law m) (d : Target.Selectors m q) (pm : PolyBound m)
    (pq : PolyBound q) (b : Nat) : Remainder d (stage W d pq b) :=
  ((base W d pq b).constant pm pq b d).and (apart_rem pm pq (power b) (power b) b d)

theorem stage_thin (W : Law m) (d : Target.Selectors m q)
    (pq : PolyBound q) (b : Nat) (le : k ≤ q z+2) : Thin W d b z k (stage W d pq b z k) := by
  intro B
  refine (mul_le_mul_right ((W z k).mono ?_) _).trans ((thinning W d pq b).choose_spec.2 z k le B)
  exact fun _ yes ↦ ⟨yes.1.1,yes.2⟩

end Limit

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
