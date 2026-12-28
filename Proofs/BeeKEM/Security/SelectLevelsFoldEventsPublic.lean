module

public import Proofs.BeeKEM.Security.SelectLevelsFoldEventsPreserve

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

namespace Padded

open Instant
open Primary (Addresses)
open Cutoff (vote)
variable {d : Target.Selectors m q} {p : Flags m} {s : Schedule q} {z k : Nat}
    {T : Tagged P bits m q σ (fun _ ↦ 0)}
    {A : Phase.Private.Original P bits m σ (fun _ ↦ 0)}

open Pinned.Ancestry (audit)
open OperationTrace (Safe)

def Allowed (d : Target.Selectors m q) (p : Flags m) (z : Nat)
    (t : Transcript (User (m z))) :=
  Safe (height (expanded m q) z) (p z) (shift d z).2.2.1 t

def Clear (d : Target.Selectors m q) (p : Flags m) (u : Spot.Test m q) :=
  ∀ z k, 1 ≤ k → k ≤ q z+2 → ∀ t, event u z k t → Allowed d p z t

def check (pm : PolyBound m) (pq : PolyBound q)
    (d : Target.Selectors m q) (p : Flags m) : Spot.Test m q where
  run z _ := OperationTrace.check (height (expanded m q) z) (p z) (shift d z).2.2.1
  cheap := by
    have big := Forecast.poly pm pq
    refine ⟨_,OperationTrace.fee_poly pm big (poly_height big),fun z _ _ _ len views ↦ ?_⟩
    have cap := Nat.succ_le_succ (longer m q z)
    exact OperationTrace.check_steps _ _ _ (len.trans cap) fun x r hit ↦ (views x r hit).trans cap

theorem checked (pm : PolyBound m) (pq : PolyBound q)
    (d : Target.Selectors m q) (p : Flags m) (z k t) :
    ((check pm pq d p).run z k t).value = true ↔ Allowed d p z t :=
  OperationTrace.check_iff _ _ _ _

end Padded

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
