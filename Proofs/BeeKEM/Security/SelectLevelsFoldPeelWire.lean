module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPeelPlayers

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

namespace Twin

open Neighborhood (Coord value)
open Common.Pack (Labeling)
open PairCount (traceAt)

variable {tag₀ : PairCount.Side I → Slot Q → Fin l}

namespace Rank

open Branching (tree missed fits width child)
variable {U : I → Transcript (User M)} {e : Nat} {allHits : Bool} {F₀ : Fin l → Mask M Q}

namespace Pieces

open Branching
open Components (graph block consistent)
variable {D₀ : Finset (Coord M Q → Bool)}

namespace Graphs

open Removal (Light Ranked Solves Thin Through)
variable {B₁ : Coord M Q → Coord M Q → Prop}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

variable (ph : PolyBound h) (small : Negligible S.honestError)
    {B₀ : Paper.Wire S} (cheap : B₀.Fast)

include pm pq room ok ph small cheap

theorem flex_wire (sec : WireRegistration B₀ q reveal (ByRequest.Static.flex pm pq S))
    (low : Panel.FlexTests hh S m q (fun Z ↦ ∃ L, PolyBound L ∧ Low q L false Z)) :
    FlexAll hh S m q ↔ Panel.FlexTests hh S m q (Panel.Balanced q) := by
  refine Pieces.flex_wire pm pq room ok ph small cheap sec ?_
  intro r pr σ T ready
  obtain ⟨_,pl,use⟩ := low pr T ready
  exact use.feasible pm pq pl

theorem flex_wire_colors (sec : WireRegistration B₀ q reveal (ByRequest.Static.flex pm pq S))
    (low : Panel.FlexTests hh S m q
      (fun Z ↦ ∃ L, PolyBound (fun z ↦ 2^L z) ∧ Palette q L Z)) :
    FlexAll hh S m q := by
  have use := (wire_iff_registered ok pq cheap).mp sec
  intro r pr σ T ready
  obtain ⟨_,pl,ok₀⟩ := low pr T ready
  exact flex_colors pm pq room ok pr ph small use ready pl ok₀

theorem raw_wire (sec : WireRegistration B₀ q reveal (ByRequest.Static.raw pm pq S))
    (out : ∀ J : ByRequest.Static.RawRun P bits pm pq, RandomBits.Unary.Root S.S S.T q S.e (ByRequest.Static.root pm pq S J))
    (low : Panel.RawTests hh S m q (fun Z ↦ ∃ L, PolyBound L ∧ Low q L false Z)) :
    RawAll hh S m q ↔ Panel.RawTests hh S m q (Panel.Balanced q) := by
  refine Pieces.raw_wire pm pq room ok ph small cheap sec out ?_
  intro r pr σ A ready
  obtain ⟨_,pl,use⟩ := low pr A ready
  exact use.feasible pm pq pl

theorem raw_wire_colors (sec : WireRegistration B₀ q reveal (ByRequest.Static.raw pm pq S))
    (out : ∀ J : ByRequest.Static.RawRun P bits pm pq, RandomBits.Unary.Root S.S S.T q S.e (ByRequest.Static.root pm pq S J))
    (low : Panel.RawTests hh S m q
      (fun Z ↦ ∃ L, PolyBound (fun z ↦ 2^L z) ∧ Palette q L Z)) :
    RawAll hh S m q := by
  have use := (wire_iff_registered ok pq cheap).mp sec
  intro r pr σ A ready
  obtain ⟨_,pl,ok₀⟩ := low pr A ready
  exact raw_colors pm pq room ok pr ph small use out ready pl ok₀

end Graphs

end Pieces

end Rank

end Twin

end Panel

end Census

end Choice

end Local

end Certificates

end UniformTests

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
