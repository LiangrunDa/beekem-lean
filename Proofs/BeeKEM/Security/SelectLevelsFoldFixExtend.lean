module

public import Proofs.BeeKEM.Security.SelectLevelsFoldFixProduct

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

namespace Library

variable (D : Library m q) (r : Nat → Nat)
    (pr : PolyBound (fun z ↦ Storage.width (m z) (q z) (r z)))

noncomputable def extend : Library m q where
  size z := D.size z * Storage.width (m z) (q z) (r z)
  poly := D.poly.mul pr
  entry z := Storage.product (D.entry z) (r z)

def distant (d : Target.Selectors m q) : PublicEvent m := fun z k t ↦
  Screen.Accept k (d z).2.2.1.val t ∧
    ∀ j, r z < (Storage.defects (D.entry z j) k (d z).2.2.1 t).card

theorem extended (d : Target.Selectors m q) :
    ActualEq ((D.extend r pr).missed d) (D.distant r d) := by
  intro z k t log
  apply and_congr_right
  intro hit
  rw [show (D.extend r pr).serves d z k t ↔ ∃ j,
    (Storage.defects (D.entry z j) k (d z).2.2.1 t).card ≤ r z from
      Storage.product_iff _ log hit,not_exists]
  exact forall_congr' fun _ ↦ not_le

include pr in
theorem rem (d : Target.Selectors m q) : Remainder d (D.distant r d) :=
  ⟨_,D.extended r pr d⟩

theorem constant (pm : PolyBound m) (pq : PolyBound q) (R : Nat) (d : Target.Selectors m q) :
    Remainder d (D.distant (fun _ ↦ R) d) :=
  D.rem _ (Storage.width_poly pm pq R) d

end Library

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
