module

public import Proofs.BeeKEM.Security.SelectLevelsFoldBranchCount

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

def manyReports (m q R : Nat → Nat) : PublicEvent m := fun z k t ↦
  (∃ i : Slot (q z), Screen.Accept k i.val t) ∧ ¬ conflict m q z k t ∧
    R z < (Exposure.reports t).card

def ReportsTail (W : Law m) (q : Nat → Nat) :=
  ∀ R, Growing R → UniformSmall (mass q W (manyReports m q R))

theorem ReportsTail.counted (few : ReportsTail W q) : CountTail W q := by
  intro R rise
  apply (few R rise).mono
  intro z k _
  apply (W z (clipped q z k)).mono
  rintro t ⟨i,hit,no⟩
  exact ⟨⟨i,hit⟩,fun bad ↦ no (.inl bad),
    lt_of_not_ge fun low ↦ no (.inr (count_reports.trans low))⟩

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
variable (sec : WithRegistration S q reveal (ByRequest.FixedPolicy.flex pm pq S))
include sec

theorem flex_mixed (ready : FlexFast T) (few : MixedTail (Many.flexWeights hh S T) q) :
    FlexSecure hh S T ↔ WindowSmall q (Many.flexGap hh S T (conflict m q)) :=
  flex_iff pm pq room ok pr ph small sec ready (few.approx pm pq)

theorem flex_counted (ready : FlexFast T) (few : CountTail (Many.flexWeights hh S T) q) :
    FlexSecure hh S T ↔ WindowSmall q (Many.flexGap hh S T (conflict m q)) :=
  flex_mixed pm pq room ok pr ph small sec ready (few.mixed (flex_actual T) pq)

theorem flex_reports (ready : FlexFast T) (few : ReportsTail (Many.flexWeights hh S T) q) :
    FlexSecure hh S T ↔ WindowSmall q (Many.flexGap hh S T (conflict m q)) :=
  flex_counted pm pq room ok pr ph small sec ready few.counted

theorem flex_safe (ready : FlexFast T) (few : MixedTail (Many.flexWeights hh S T) q)
    (rare : UniformSmall (mass q (Many.flexWeights hh S T) (conflict m q))) :
    FlexSecure hh S T :=
  flex_secure pm pq room ok pr ph small sec ready (few.approx pm pq) rare

end

section
variable (sec : WithRegistration S q reveal (ByRequest.FixedPolicy.raw pm pq S))
    (out : ∀ J : ByRequest.FixedPolicy.RawRun P bits pm pq, RandomBits.Unary.Root S.S S.T q S.e (ByRequest.FixedPolicy.root pm pq S J))
include sec out

theorem raw_mixed (ready : RawFast q A) (few : MixedTail (Many.rawWeights hh S A q) q) :
    RawSecure hh S A q ↔ WindowSmall q (Many.rawGap hh S A q (conflict m q)) :=
  raw_iff pm pq room ok pr ph small sec out ready (few.approx pm pq)

theorem raw_counted (ready : RawFast q A) (few : CountTail (Many.rawWeights hh S A q) q) :
    RawSecure hh S A q ↔ WindowSmall q (Many.rawGap hh S A q (conflict m q)) :=
  raw_mixed pm pq room ok pr ph small sec out ready (few.mixed (raw_actual A) pq)

theorem raw_reports (ready : RawFast q A) (few : ReportsTail (Many.rawWeights hh S A q) q) :
    RawSecure hh S A q ↔ WindowSmall q (Many.rawGap hh S A q (conflict m q)) :=
  raw_counted pm pq room ok pr ph small sec out ready few.counted

theorem raw_safe (ready : RawFast q A) (few : MixedTail (Many.rawWeights hh S A q) q)
    (rare : UniformSmall (mass q (Many.rawWeights hh S A q) (conflict m q))) :
    RawSecure hh S A q :=
  raw_secure pm pq room ok pr ph small sec out ready (few.approx pm pq) rare

end

end Coverage

end Balance

end Typical

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
