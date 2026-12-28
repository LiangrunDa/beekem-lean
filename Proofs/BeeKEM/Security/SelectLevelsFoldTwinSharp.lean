module

public import Proofs.BeeKEM.Security.SelectLevelsFoldTwinGap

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

variable {J : Nat → Type} {Z : ∀ z, Nat → J z → Pair (m z)}
    {W : Attention.Law m} {A₀ : PublicEvent m}

variable [∀ z, Fintype (J z)]

open Typical.Balance (conflict)
open Typical.Balance.Coverage (misses Tracks)
open Attention (mass)

theorem cross_iff (pm : PolyBound m) (pq : PolyBound q) (pl : PolyBound L)
    (run : PairCount.BothReal q Z) :
    Cross q L Z ↔ FewPairs q L Z ∧ ∀ d, Few q Z d (conflict m q) := by
  refine ⟨fun good ↦ ⟨good.few,good.rare pm pq pl run⟩,?_⟩
  rintro ⟨low,rare⟩ d
  obtain ⟨n,le⟩ := low (d+1)
  obtain ⟨u,lt⟩ := rare (d+1)
  refine ⟨max 9 (max n u),fun z hz k pos cap ↦ ?_⟩
  obtain ⟨big,more⟩ := max_le_iff.mp hz
  obtain ⟨hn,hu⟩ := max_le_iff.mp more
  obtain ⟨tag₀,h⟩ := le z hn k pos cap
  have sides := lt z hu k pos cap
  rw [pow_succ] at h
  simp only [pow_succ] at sides
  exact ⟨tag₀,gap_cost big (gap (Z z k) (Varying.positive q z) k tag₀)
    h (sides true) (sides false)⟩

theorem cross_books (pm : PolyBound m) (pq : PolyBound q) (pl : PolyBound L)
    (pos : ∀ z, 0 < L z) (run : PairCount.BothReal q Z) :
    Cross q L Z ↔ (∃ F₀ : Books m q L, Rare Z F₀) ∧ ∀ d, Few q Z d (conflict m q) := by
  rw [cross_iff pm pq pl run,rare_iff pm pq pl pos]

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
