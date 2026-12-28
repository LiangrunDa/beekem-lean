module

public import Proofs.BeeKEM.Security.SelectLevelsFoldStaticUnder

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

abbrev Plan (m q : Nat → Nat) := ∀ z, Mask (m z) (q z)

structure Book (m q : Nat → Nat) where
  size : Nat → Nat
  poly : PolyBound size
  mask : ∀ z, Fin (size z) → Mask (m z) (q z)

variable (pq : PolyBound q)

def fixed {n Q : Nat} (F : Mask n Q) : Reach.Entry n Q :=
  ⟨constant F,⟨fun _ ↦ ⟨F.row,Q+1⟩,fun _ ↦ rfl⟩⟩

def solo (F : Plan m q) : Solo m q where
  atWindow z _ := fixed (F z)
  fee := ⟨_,pq.add (PolyBound.const 1),fun _ _ _ _ _ _ ↦ le_rfl⟩

def Book.rules (D : Book m q) : Policies.Rules m q where
  size := D.size
  poly := D.poly
  entry z _ j := constant (D.mask z j)
  read z _ j := ⟨fun _ ↦ ⟨(D.mask z j).row,q z+1⟩,fun _ ↦ rfl⟩
  fee := ⟨_,pq.add (PolyBound.const 1),fun _ _ _ _ _ _ _ ↦ le_rfl⟩

def Book.get (D : Book m q) (z : Nat) : Option (Fin (D.size z)) → Mask (m z) (q z)
  | some a => D.mask z a
  | none => ⟨fun _ ↦ false,fun _ ↦ false⟩

theorem Book.pick (D : Book m q) (a : OnePolicy.Choice (D.rules pq)) :
    OnePolicy.pick (D.rules pq) pq a =
      solo pq (fun z ↦ D.get z (finSuccEquiv (D.size z) (a z))) := by
  have ext {Y Z : Solo m q} (eq : Y.atWindow = Z.atWindow) : Y = Z := by
    cases Y
    cases Z
    congr
  apply ext
  funext z k
  change Reach.lookup (D.rules pq) z k (finSuccEquiv (D.size z) (a z)) =
    fixed (D.get z (finSuccEquiv (D.size z) (a z)))
  cases finSuccEquiv (D.size z) (a z) <;> rfl

end Static

end ByRequest

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
