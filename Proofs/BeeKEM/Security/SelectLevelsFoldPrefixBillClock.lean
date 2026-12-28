module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPrefixBillTail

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

namespace Coverage

open ByRequest (uncovered uncovered_iff)
open Survives.Position (slice)
open Phase (windowEntry_hit)

open ByRequest.Share (join combine)
open Folded
open Adaptive.Ordinal (Chart)

variable {B C : Policies.Rules m q}

namespace Intervals

open RunBook.Restriction (restrictPolicy restrictMask result through)

namespace Prefix

open RunBook

open Restriction (latest shortCount)

def onTime (m q : Nat → Nat) : Many.Test m q := fun z k _ t ↦
  ∀ j : Slot (q z), latest (q z) k t j → PrefixClock.Clear k (j.val+1) t.log

def delayed (m q : Nat → Nat) : PublicEvent m := fun z k t ↦
  ∃ j : Slot (q z), latest (q z) k t j ∧ ¬PrefixClock.Clear k (j.val+1) t.log

theorem delayed_eq (m q : Nat → Nat) :
    delayed m q = Many.someSlot (notAt (onTime m q)) := by
  funext z k t
  apply propext
  constructor
  · rintro ⟨j,last,late⟩
    exact ⟨j,last.1,fun ok ↦ late (ok j last)⟩
  rintro ⟨_,_,no⟩
  unfold notAt onTime at no
  exact not_forall.mp no |>.imp fun _ fail ↦ not_imp.mp fail

theorem onTime_le (m q : Nat → Nat) : Sub (onTime m q) (oneFee m q) := by
  refine ⟨0,fun z k _ _ _ i t run hit good ↦ ?_⟩
  obtain ⟨j,last,le⟩ := Restriction.get_latest hit
  have zero := (Restriction.short_zero run).mpr (good j last)
  exact (Restriction.zero_edits run (Nat.eq_zero_of_le_zero
    ((Restriction.short_mono le).trans zero.le))).le

theorem onTime_error (real : Actual W q) (few : UniformSmall (mass q W (delayed m q))) :
    UniformSmall (error W (oneFee m q)) := by
  rw [delayed_eq] at few
  exact UniformSmall.iff_accuracy.mpr (fun a ↦ real.weaken (onTime_le m q) (few.accuracy a))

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

theorem flex_clock (ready : FlexFast T)
    (few : UniformSmall (mass q (Many.flexWeights hh S T) (delayed m q))) :
    FlexSecure hh S T :=
  flex_one_fee pm pq room ok pr ph small sec ready (onTime_error (flex_actual T) few)

end

section
variable (sec : WithRegistration S q reveal (ByRequest.Static.raw pm pq S))
    (out : ∀ J : ByRequest.Static.RawRun P bits pm pq, RandomBits.Unary.Root S.S S.T q S.e (ByRequest.Static.root pm pq S J))
include sec out

theorem raw_clock (ready : RawFast q A)
    (few : UniformSmall (mass q (Many.rawWeights hh S A q) (delayed m q))) :
    RawSecure hh S A q :=
  raw_one_fee pm pq room ok pr ph small sec out ready (onTime_error (raw_actual A) few)

end

end Prefix

end Intervals

end Coverage

end Balance

end Typical

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
