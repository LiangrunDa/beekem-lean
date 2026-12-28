module

public import Proofs.BeeKEM.Security.SelectLevelsFoldOutputMasks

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

namespace Sparse

open Attention (Law)
open Transfer.Output (Trials Thin FlexLimit RawLimit)
open Concentration

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

variable (ph : PolyBound h) (small : Negligible S.honestError)
include pm pq room ok

section
variable (sec : WithRegistration S q reveal (flex pm pq S))
include sec

theorem flex_test (u : Many.Test m q) :
    Transfer.FlexTarget hh S u ↔ FlexLimit hh S (fun _ ↦ masks m q) u := by
  apply Transfer.Output.flex_iff pm pq ok.bits
  intro W w a b
  obtain ⟨D,_,thin⟩ := select pm pq W w a b
  exact ⟨_,Static.flex_pass pm pq room ok sec D,thin⟩

include ph small in
theorem flex_all :
    FlexAll hh S m q ↔
      (∀ j : Conflict.Choice m q, Transfer.FlexTarget hh S (Conflict.first j)) ∧
      ∀ J : Shape.Curve m q, Shape.High J →
        FlexLimit hh S (fun _ ↦ masks m q) (Shape.witness J) := by
  rw [Conflict.flex_all pm pq room ok ph small sec]
  exact and_congr_right fun _ ↦ forall_congr' fun J ↦ forall_congr' fun _ ↦
    flex_test pm pq room ok sec (Shape.witness J)

end

section
variable (sec : WithRegistration S q reveal (raw pm pq S))
    (out : ∀ J : RawRun P bits pm pq, RandomBits.Unary.Root S.S S.T q S.e (root pm pq S J))
include sec out

theorem raw_test (u : Many.Test m q) :
    Transfer.RawTarget hh S u ↔ RawLimit hh S (fun _ ↦ masks m q) u := by
  apply Transfer.Output.raw_iff pm pq ok.bits
  intro W w a b
  obtain ⟨D,_,thin⟩ := select pm pq W w a b
  exact ⟨_,Static.raw_pass pm pq room ok sec out D,thin⟩

include ph small in
theorem raw_all :
    RawAll hh S m q ↔
      (∀ j : Conflict.Choice m q, Transfer.RawTarget hh S (Conflict.first j)) ∧
      ∀ J : Shape.Curve m q, Shape.High J →
        RawLimit hh S (fun _ ↦ masks m q) (Shape.witness J) := by
  rw [Conflict.raw_all pm pq room ok ph small sec out]
  exact and_congr_right fun _ ↦ forall_congr' fun J ↦ forall_congr' fun _ ↦
    raw_test pm pq room ok sec out (Shape.witness J)

end

end Sparse

end Static

end ByRequest

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
