module

public import Proofs.BeeKEM.Security.SelectLevelsFoldShareEntry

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

namespace Share

open Concentration Finset
open Attention (Law mass)
open Policies.Reach (Solo Entry Pool budget budget_poly)

def Thin (W : Law m) (q : Nat → Nat) (b z k : Nat) (u : Point (m z) (q z) → Prop) :=
  ∀ c : Pool m q b z, (z : ℝ≥0∞)^b *
    (weighted W q z k).value (fun x ↦ u x ∧ pays z k c.val x) ≤ 1

theorem thinning (W : Law m) (pq : PolyBound q) (b : Nat) :
    ∃ B : Policies.Rules m q, B.size = (fun z ↦ 2*z^b+1) ∧
      (∀ z k j, (B.read z k j).Within (Reach.budget q b z)) ∧
      ∀ z k, Thin W q b z k (missedBy B z k) := by
  choose D ok using fun z k ↦ (weighted W q z k).exhaust (eligible m q z k)
    (fun c : Pool m q b z ↦ pays z k c.val) (z^b)
  have poly : PolyBound (fun z ↦ 2*z^b+1) :=
    ((PolyBound.const 2).mul (show PolyBound (fun z ↦ z^b) from ⟨b,0,fun _ _ ↦ le_rfl⟩)).add
      (PolyBound.const 1)
  let B : Policies.Rules m q := {
    size := fun z ↦ 2*z^b+1
    poly := poly
    entry := fun z k j ↦ (D z k j).val.policy
    read := fun z k j ↦ (D z k j).val.read
    fee := ⟨_,Reach.budget_poly pq b,fun z k _ j ↦ (D z k j).property⟩ }
  refine ⟨B,rfl,fun z k j ↦ (D z k j).property,fun z k c ↦ ?_⟩
  rw [← Nat.cast_pow]
  refine (mul_le_mul_right ((weighted W q z k).mono ?_) _).trans (ok z k c)
  exact fun t yes ↦ ⟨⟨yes.1.1,fun a hit ↦ yes.1.2 ⟨a,hit⟩⟩,yes.2⟩

noncomputable def book (W : Law m) (pq : PolyBound q) (b : Nat) : Policies.Rules m q :=
  (thinning W pq b).choose

theorem size (W : Law m) (pq : PolyBound q) (b z : Nat) :
    (book W pq b).size z = 2*z^b+1 :=
  congrFun (thinning W pq b).choose_spec.1 z

def rest (W : Law m) (pq : PolyBound q) (R : Nat → Nat) : Event m q :=
  fun z ↦ missedBy (book W pq (R z)) z

theorem rest_thin (W : Law m) (pq : PolyBound q) (R : Nat → Nat) (z k : Nat) :
    Thin W q (R z) z k (rest W pq R z k) :=
  (thinning W pq (R z)).choose_spec.2.2 z k

end Share

end ByRequest

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
