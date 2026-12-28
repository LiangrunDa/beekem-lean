module

public import Proofs.BeeKEM.Security.SelectLevelsFoldDrawPrecision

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

namespace Cutoff

open Attention (Law)
open Limit (Near Thin)
open Pinned (Precise selectFlex selectRaw)

variable {W : Law m} {d : Target.Selectors m q} {e : PublicEvent m}
    {u : Spot.Test m q} {s : Schedule q} {a b z k : Nat}

namespace Forcing

open Limit (Demands)
open Replay (RealLog)
open Attention (Law)

variable {p v : Demands m q} {t : Transcript (User (m z))}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {S : Setup P bits} {reveal : Bool} (pm : PolyBound m) (ok : S.Fast)
    (small : Negligible S.honestError)

variable {g : ∀ q : Nat → Nat, Demands m q}
    (cert : ∀ q, PolyBound q → ByTables (g q))

include pm ok cert

section
variable (sec : ∀ q, ∀ pq : PolyBound q, WithRegistration S q reveal (taggedMenu pm pq S))
include sec

theorem flex_outputs :
    (∀ q, PolyBound q → Target.FlexTest (Varying.positive q) S m q) ↔
    (∀ q : Nat → Nat, PolyBound q → FlexReports (Varying.positive q) S m q (fun _ ↦ True)) ∧
    (∀ q, PolyBound q → FlexPrecision (g q) (Varying.positive q) S) :=
  (Limit.flex_principle pm ok sec
    (goal := fun q _ ↦ FlexPrecision (g q) (Varying.positive q) S)
    (fun q pq ↦ flex_iff pm pq (Family.enough q) (cert q pq))).trans
    (and_congr_left' (forall_congr' fun _ ↦ forall_congr' fun pq ↦ flex_reports pm pq))

theorem flex_output_ki :
    (∀ q : Nat → Nat, PolyBound q → ∀ {h : Nat → Nat} (hh : ∀ z, 0 < h z),
      (∀ z, Nat.clog 2 (q z+2) ≤ h z) → ∀ {r : Nat → Nat}, PolyBound r →
        Binary.Universal.TaggedKI hh S m q r) ↔
    (∀ q : Nat → Nat, PolyBound q → FlexReports (Varying.positive q) S m q (fun _ ↦ True)) ∧
    (∀ q, PolyBound q → FlexPrecision (g q) (Varying.positive q) S) :=
  (Limit.flex_canonical_ki pm ok).trans (flex_outputs pm ok cert sec)

include small in
theorem flex_output_all :
    (∀ q : Nat → Nat, PolyBound q → ∀ {h : Nat → Nat} (hh : ∀ z, 0 < h z),
      PolyBound h → (∀ z, Nat.clog 2 (q z+2) ≤ h z) → FlexAll hh S m q) ↔
    (∀ q : Nat → Nat, PolyBound q → FlexReports (Varying.positive q) S m q (fun _ ↦ True)) ∧
    (∀ q, PolyBound q → FlexPrecision (g q) (Varying.positive q) S) :=
  (Limit.flex_canonical_all pm ok small).trans (flex_outputs pm ok cert sec)

end

section
variable (sec : ∀ q, ∀ pq : PolyBound q, WithRegistration S q reveal (plainMenu pm pq S))
    (out : ∀ q, ∀ pq : PolyBound q, ∀ a : PlainRun P bits m q,
      RandomBits.Unary.Root S.S S.T q S.e (plainRoot pm pq S a))
include sec out

theorem raw_outputs :
    (∀ q, PolyBound q → Target.RawTest (Varying.positive q) S m q) ↔
    (∀ q : Nat → Nat, PolyBound q → RawReports (Varying.positive q) S m q (fun _ ↦ True)) ∧
    (∀ q, PolyBound q → RawPrecision (g q) (Varying.positive q) S) :=
  (Limit.raw_principle pm ok sec out
    (goal := fun q _ ↦ RawPrecision (g q) (Varying.positive q) S)
    (fun q pq ↦ raw_iff pm pq (Family.enough q) (cert q pq))).trans
    (and_congr_left' (forall_congr' fun _ ↦ forall_congr' fun pq ↦ raw_reports pm pq))

theorem raw_output_ki :
    (∀ q : Nat → Nat, PolyBound q → ∀ {h : Nat → Nat} (hh : ∀ z, 0 < h z),
      (∀ z, Nat.clog 2 (q z+2) ≤ h z) → ∀ {r : Nat → Nat}, PolyBound r →
        Binary.Universal.PlainKI hh S m q r) ↔
    (∀ q : Nat → Nat, PolyBound q → RawReports (Varying.positive q) S m q (fun _ ↦ True)) ∧
    (∀ q, PolyBound q → RawPrecision (g q) (Varying.positive q) S) :=
  (Limit.raw_canonical_ki pm ok).trans (raw_outputs pm ok cert sec out)

include small in
theorem raw_output_all :
    (∀ q : Nat → Nat, PolyBound q → ∀ {h : Nat → Nat} (hh : ∀ z, 0 < h z),
      PolyBound h → (∀ z, Nat.clog 2 (q z+2) ≤ h z) → RawAll hh S m q) ↔
    (∀ q : Nat → Nat, PolyBound q → RawReports (Varying.positive q) S m q (fun _ ↦ True)) ∧
    (∀ q, PolyBound q → RawPrecision (g q) (Varying.positive q) S) :=
  (Limit.raw_canonical_all pm ok small).trans (raw_outputs pm ok cert sec out)

end

end Forcing

end Cutoff

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
