module

public import Proofs.BeeKEM.Security.SelectLevelsFoldWalletTail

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

namespace Transfer

open Survives (Safe Fixed)
open Phase.Private.Window
variable {D : Condition m q} {s : Schedule q}
    {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}
    {z k : Nat}

open Survives.Position (record)
open Cost (Tick ViewBound scanBound scan_poly)

variable {E : Condition m q} {u v : Many.Test m q}

namespace Supported

open Storage.Many (Follows follows)

open ByRequest.Static
open Output (Sub)

namespace Typical

open Attention (Law mass)
variable {W : Law m} {a : Nat}

namespace Balance

variable {p : PublicEvent m}

def noReports (m q : Nat → Nat) : Many.Test m q := fun _ _ _ t ↦ Exposure.reports t = ∅

theorem noReports_sub (m q : Nat → Nat) : Sub (noReports m q) (oneFee m q) := by
  refine ⟨0,fun _ _ _ _ _ _ _ run hit yes ↦ (Accounting.edits_local run hit).trans ?_⟩
  unfold noReports at yes
  simp [Accounting.localBound,Accounting.walletBound,yes]

theorem noReports_safe (m q : Nat → Nat) :
    Past.clear (noReports m q) ∧ Past.affordable (noReports m q) := by
  obtain ⟨N,late⟩ := noReports_sub m q
  refine ⟨⟨N,fun _ _ hz pos cap _ _ run hit yes ↦ ?_⟩,
    ⟨_,PolyBound.const 1,N,fun _ _ hz pos cap _ _ run hit yes _ ↦ ?_⟩⟩
  · exact Accounting.zero_clear run hit (Nat.eq_zero_of_le_zero (late hz pos cap run hit yes))
  exact (Accounting.edits_zero.mp (Nat.eq_zero_of_le_zero (late hz pos cap run hit yes))).le

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

variable (pr : PolyBound r) (ph : PolyBound h) (small : Negligible S.honestError)
include pm pq room ok pr ph small

section
variable (sec : WithRegistration S q reveal (ByRequest.Static.flex pm pq S))
include sec

theorem flex_no_reports (ready : FlexFast T)
    (few : UniformSmall (error (Many.flexWeights hh S T) (noReports m q))) :
    FlexSecure hh S T :=
  Typical.flex_low pm pq room ok pr ph small sec ready
    (noReports_safe m q).1 (noReports_safe m q).2 few

theorem flex_one_fee (ready : FlexFast T)
    (few : UniformSmall (error (Many.flexWeights hh S T) (oneFee m q))) :
    FlexSecure hh S T :=
  Typical.flex_low pm pq room ok pr ph small sec ready (one_clear m q) (one_cost m q) few

theorem flex_edits_iff (ready : FlexFast T)
    (few : ∀ R, Growing R → UniformSmall (error (Many.flexWeights hh S T) (outside (editsAt m q R)))) :
    FlexSecure hh S T ↔ WindowSmall q (Many.flexGap hh S T (conflict m q)) :=
  flex_iff pm pq room ok pr ph small sec ready (controlled_edits pq few)

theorem flex_local_iff (ready : FlexFast T)
    (few : ∀ R, Growing R → UniformSmall (error (Many.flexWeights hh S T) (outside (localAt m q R)))) :
    FlexSecure hh S T ↔ WindowSmall q (Many.flexGap hh S T (conflict m q)) :=
  flex_iff pm pq room ok pr ph small sec ready (controlled_local pq few)

end

section
variable (sec : WithRegistration S q reveal (ByRequest.Static.raw pm pq S))
    (out : ∀ J : ByRequest.Static.RawRun P bits pm pq, RandomBits.Unary.Root S.S S.T q S.e (ByRequest.Static.root pm pq S J))
include sec out

theorem raw_no_reports (ready : RawFast q A)
    (few : UniformSmall (error (Many.rawWeights hh S A q) (noReports m q))) :
    RawSecure hh S A q :=
  Typical.raw_low pm pq room ok pr ph small sec out ready
    (noReports_safe m q).1 (noReports_safe m q).2 few

theorem raw_one_fee (ready : RawFast q A)
    (few : UniformSmall (error (Many.rawWeights hh S A q) (oneFee m q))) :
    RawSecure hh S A q :=
  Typical.raw_low pm pq room ok pr ph small sec out ready (one_clear m q) (one_cost m q) few

theorem raw_edits_iff (ready : RawFast q A)
    (few : ∀ R, Growing R → UniformSmall (error (Many.rawWeights hh S A q) (outside (editsAt m q R)))) :
    RawSecure hh S A q ↔ WindowSmall q (Many.rawGap hh S A q (conflict m q)) :=
  raw_iff pm pq room ok pr ph small sec out ready (controlled_edits pq few)

theorem raw_local_iff (ready : RawFast q A)
    (few : ∀ R, Growing R → UniformSmall (error (Many.rawWeights hh S A q) (outside (localAt m q R)))) :
    RawSecure hh S A q ↔ WindowSmall q (Many.rawGap hh S A q (conflict m q)) :=
  raw_iff pm pq room ok pr ph small sec out ready (controlled_local pq few)

end

end Balance

end Typical

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
