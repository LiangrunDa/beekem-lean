module

public import Proofs.BeeKEM.Security.SelectLevelsFoldTransferMerge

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

namespace Direct

namespace Multiple

open OperationTrace.Multiple (All)
open Phase.Private.Window
variable {D : Library m q} {t : Transcript (User (m z))}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

variable {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}

open OperationTrace (middle)
variable (ph : PolyBound h) (small : Negligible S.honestError)
include room ok ph small

theorem flex_all (sec : WithRegistration S (expanded m q) reveal (valid_flex pm pq S)) {u : Many.Test m q}
    (cover : Includes D u) :
    FlexAll hh S m q ↔ ∀ r, PolyBound r → FlexTest hh S u r := by
  rw [Target.flex_all pm ok.bits pq ph room small,← Target.flex_ki_iff pm ok.bits pq]
  exact ⟨fun all r pr ↦ flex_necessary (all pr),fun all _ pr ↦
    (flex_ki pm pq room ok pr sec cover).mpr (all _ pr)⟩

theorem flex_obstruction (sec : WithRegistration S (expanded m q) reveal (valid_flex pm pq S))
    (D : Library m q) (pL : PolyBound L) :
    FlexAll hh S m q ↔ ∀ r, PolyBound r → FlexTest hh S (obstruction D L) r :=
  flex_all pm pq room ok ph small sec (merge_includes D pq pL)

theorem flex_short (sec : WithRegistration S (expanded m q) reveal (valid_flex pm pq S))
    (few : PolyBound (fun z ↦ middle (q z))) :
    FlexAll hh S m q ↔ ∀ r, PolyBound r → FlexTest hh S (hard m q) r :=
  flex_all pm pq room ok ph small sec (short_includes pq few)

theorem raw_all (sec : WithRegistration S (expanded m q) reveal (valid_raw pm pq S))
    (out : ∀ J : CheckedRaw P bits m q, RandomBits.Unary.Root S.S S.T (expanded m q) S.e
      (valid_root pm pq S J)) {u : Many.Test m q}
    (cover : Includes D u) :
    RawAll hh S m q ↔ ∀ r, PolyBound r → RawTest hh S u r := by
  rw [Target.raw_all pm ok.bits pq ph room small,← Target.raw_ki_iff pm ok.bits pq]
  exact ⟨fun all r pr ↦ raw_necessary (all pr),fun all _ pr ↦
    (raw_ki pm pq room ok pr sec out cover).mpr (all _ pr)⟩

theorem raw_obstruction (sec : WithRegistration S (expanded m q) reveal (valid_raw pm pq S))
    (out : ∀ J : CheckedRaw P bits m q, RandomBits.Unary.Root S.S S.T (expanded m q) S.e
      (valid_root pm pq S J))
    (D : Library m q) (pL : PolyBound L) :
    RawAll hh S m q ↔ ∀ r, PolyBound r → RawTest hh S (obstruction D L) r :=
  raw_all pm pq room ok ph small sec out (merge_includes D pq pL)

theorem raw_short (sec : WithRegistration S (expanded m q) reveal (valid_raw pm pq S))
    (out : ∀ J : CheckedRaw P bits m q, RandomBits.Unary.Root S.S S.T (expanded m q) S.e
      (valid_root pm pq S J))
    (few : PolyBound (fun z ↦ middle (q z))) :
    RawAll hh S m q ↔ ∀ r, PolyBound r → RawTest hh S (hard m q) r :=
  raw_all pm pq room ok ph small sec out (short_includes pq few)

end Multiple

end Direct

end Padded

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
