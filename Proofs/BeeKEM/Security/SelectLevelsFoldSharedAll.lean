module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSharedFixed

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

namespace Many

open Storage.Many (Safe Fixed All)
open Phase.Private.Window
variable {D : Library m q} {s : Schedule q}
    {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}
    {z k : Nat}

open Storage (defects)
open Limit (Near)

variable {t : Transcript (User (m z))} {i : Slot (q z)} {b : Nat}

namespace Trees

open Storage.Branch (Request Word Fork)
open Attention (Law)
variable {p : PublicEvent m} {u : Test m q} {W : Law m} {R d : Nat}

namespace Signed

open Storage.Branch.Cells (Positive oriented)
variable {F : Score m} {sgn : Bool} {τ : Nat → Nat → ℝ}

namespace Leaf

variable {N : Nat → Nat}

namespace Pack

open Storage.Branch (literal focus nonempty)
open Finset (univ mem_univ univ_nonempty)

namespace Column

open Isolated (near far)
open Cutoff (vote)

namespace Shared

open Storage.Branch.Cells (initial)
open Pinned (Schedule)
variable {H : Exempt m} {X : Trial m q N d} {E : Library m q} {v : Test m q}

variable {I : Location q} {J : Regions m d} {V : Label d → Law m}

variable {c : Target.Selectors m q}

open Storage.Branch.Cells.Local (nodes leaves)
variable {w : Nat → Bool}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {S : Setup P bits} {reveal : Bool} (pm : PolyBound m) (ok : S.Fast)
    (small : Negligible S.honestError)

include pm ok

section
variable (sec : ∀ q, ∀ pq : PolyBound q, WithRegistration S q reveal (taggedMenu pm pq S))
include sec

theorem flex_canonical :
    (∀ q, PolyBound q → Target.FlexTest (Varying.positive q) S m q) ↔
    (∀ q : Nat → Nat, PolyBound q → Cutoff.FlexReports (Varying.positive q) S m q (fun _ ↦ True)) ∧
    (∀ q, PolyBound q → FlexCheck (Varying.positive q) S m q) := by
  refine (Limit.flex_principle pm ok sec
    (goal := fun q _ ↦ FlexCheck (Varying.positive q) S m q)
    (fun q pq ↦ flex_test pm pq (Family.enough q) ok.bits)).trans ?_
  exact and_congr_left' (forall_congr' fun _ ↦ forall_congr' fun pq ↦ Cutoff.flex_reports pm pq)

theorem flex_ki :
    (∀ q : Nat → Nat, PolyBound q → ∀ {h : Nat → Nat} (hh : ∀ z, 0 < h z),
      (∀ z, Nat.clog 2 (q z+2) ≤ h z) → ∀ {r : Nat → Nat}, PolyBound r →
        Binary.Universal.TaggedKI hh S m q r) ↔
    (∀ q : Nat → Nat, PolyBound q → Cutoff.FlexReports (Varying.positive q) S m q (fun _ ↦ True)) ∧
    (∀ q, PolyBound q → FlexCheck (Varying.positive q) S m q) :=
  (Limit.flex_canonical_ki pm ok).trans (flex_canonical pm ok sec)

include small in
theorem flex_all :
    (∀ q : Nat → Nat, PolyBound q → ∀ {h : Nat → Nat} (hh : ∀ z, 0 < h z),
      PolyBound h → (∀ z, Nat.clog 2 (q z+2) ≤ h z) → FlexAll hh S m q) ↔
    (∀ q : Nat → Nat, PolyBound q → Cutoff.FlexReports (Varying.positive q) S m q (fun _ ↦ True)) ∧
    (∀ q, PolyBound q → FlexCheck (Varying.positive q) S m q) :=
  (Limit.flex_canonical_all pm ok small).trans (flex_canonical pm ok sec)

end

section
variable (sec : ∀ q, ∀ pq : PolyBound q, WithRegistration S q reveal (plainMenu pm pq S))
    (out : ∀ q, ∀ pq : PolyBound q, ∀ a : PlainRun P bits m q,
      RandomBits.Unary.Root S.S S.T q S.e (plainRoot pm pq S a))
include sec out

theorem raw_canonical :
    (∀ q, PolyBound q → Target.RawTest (Varying.positive q) S m q) ↔
    (∀ q : Nat → Nat, PolyBound q → Cutoff.RawReports (Varying.positive q) S m q (fun _ ↦ True)) ∧
    (∀ q, PolyBound q → RawCheck (Varying.positive q) S m q) := by
  refine (Limit.raw_principle pm ok sec out
    (goal := fun q _ ↦ RawCheck (Varying.positive q) S m q)
    (fun q pq ↦ raw_test pm pq (Family.enough q) ok.bits)).trans ?_
  exact and_congr_left' (forall_congr' fun _ ↦ forall_congr' fun pq ↦ Cutoff.raw_reports pm pq)

theorem raw_ki :
    (∀ q : Nat → Nat, PolyBound q → ∀ {h : Nat → Nat} (hh : ∀ z, 0 < h z),
      (∀ z, Nat.clog 2 (q z+2) ≤ h z) → ∀ {r : Nat → Nat}, PolyBound r →
        Binary.Universal.PlainKI hh S m q r) ↔
    (∀ q : Nat → Nat, PolyBound q → Cutoff.RawReports (Varying.positive q) S m q (fun _ ↦ True)) ∧
    (∀ q, PolyBound q → RawCheck (Varying.positive q) S m q) :=
  (Limit.raw_canonical_ki pm ok).trans (raw_canonical pm ok sec out)

include small in
theorem raw_all :
    (∀ q : Nat → Nat, PolyBound q → ∀ {h : Nat → Nat} (hh : ∀ z, 0 < h z),
      PolyBound h → (∀ z, Nat.clog 2 (q z+2) ≤ h z) → RawAll hh S m q) ↔
    (∀ q : Nat → Nat, PolyBound q → Cutoff.RawReports (Varying.positive q) S m q (fun _ ↦ True)) ∧
    (∀ q, PolyBound q → RawCheck (Varying.positive q) S m q) :=
  (Limit.raw_canonical_all pm ok small).trans (raw_canonical pm ok sec out)

end

end Shared

end Column

end Pack

end Leaf

end Signed

end Trees

end Many

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
