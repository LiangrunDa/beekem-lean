module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPanelTally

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

namespace UniformTests

namespace Certificates

namespace Local

open Wide.Select.Meter (Classifier)

variable {M Q n c : Nat} {F H : EndFilter.Test (User M)} {part : Partition M Q n}
    {g : Score m} {δ : ℝ≥0∞}

namespace Choice

open Finset
variable {u l : Nat} {p : 0 < u} {tag : Partition M Q l}
    {B : Fin l → Menu M Q c}

namespace Census

open Phase.Learning Phase.Learning.BatchFit.Prune
open Lottery.Retry (mean)
open Tally (yes portion margin)
open Joint (Pair)
variable {I : Type}

namespace Panel

open Adaptive (Encoder)
open Adaptive.CommonBits (BitsAt Pattern)
open PartialCover (Directory)

variable {N w b d : Nat} {Y : I → Pair M} {a : Transcript (User M) → Prop}
    {C : Fin w → Encoder M Q N} {t : Transcript (User M)} {i : Slot Q}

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

theorem flex_iff (ready : FlexFast T) (low : Sparse q (flexRows hh S T)) :
    FlexSecure hh S T ↔ Balanced q (flexRows hh S T) :=
  (Census.flex_whole pm pq room ph small).trans
    (criterion (flex_exact hh S T) (Many.Trees.Signed.flex_add hh S T)
      (flex_real hh S T) (tickets_pos S m q h r) pm pq low
      (Choice.flex_uniform pm pq room ok pr sec ready))

theorem flex_clear (ready : FlexFast T) (low : Sparse q (flexRows hh S T))
    (ok₀ : Clear q (flexRows hh S T)) : FlexSecure hh S T :=
  (flex_iff pm pq room ok pr ph small sec ready low).mpr
    (ok₀.balanced (fun z k ↦ (flex_exact hh S T z k).covered))

theorem flex_full (ready : FlexFast T)
    (pass : Grouped q (flexRows hh S T) (fun _ _ _ ↦ True))
    (ok₀ : Clear q (flexRows hh S T)) : FlexSecure hh S T :=
  flex_clear pm pq room ok pr ph small sec ready (Panel.all pass) ok₀

end

section
variable (sec : WithRegistration S q reveal (ByRequest.FixedPolicy.raw pm pq S))
    (out : ∀ J : ByRequest.FixedPolicy.RawRun P bits pm pq, RandomBits.Unary.Root S.S S.T q S.e (ByRequest.FixedPolicy.root pm pq S J))
include sec out

theorem raw_iff (ready : RawFast q A) (low : Sparse q (rawRows hh S A q)) :
    RawSecure hh S A q ↔ Balanced q (rawRows hh S A q) :=
  (Census.raw_whole pm pq room ph small).trans
    (criterion (raw_exact hh S A q) (Many.Trees.Signed.raw_add hh S A q)
      (raw_real hh S A q) (tickets_pos S m q h r) pm pq low
      (Choice.raw_uniform pm pq room ok pr sec out ready))

theorem raw_clear (ready : RawFast q A) (low : Sparse q (rawRows hh S A q))
    (ok₀ : Clear q (rawRows hh S A q)) : RawSecure hh S A q :=
  (raw_iff pm pq room ok pr ph small sec out ready low).mpr
    (ok₀.balanced (fun z k ↦ (raw_exact hh S A q z k).covered))

theorem raw_full (ready : RawFast q A)
    (pass : Grouped q (rawRows hh S A q) (fun _ _ _ ↦ True))
    (ok₀ : Clear q (rawRows hh S A q)) : RawSecure hh S A q :=
  raw_clear pm pq room ok pr ph small sec out ready (Panel.all pass) ok₀

end

end Panel

end Census

end Choice

end Local

end Certificates

end UniformTests

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
