module

public import Proofs.BeeKEM.Security.SelectLevelsFoldTwinBoth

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

def Cross (q L : Nat → Nat) (Z : ∀ z, Nat → J z → Pair (m z)) :=
  ∀ d : Nat, ∃ t : Nat, ∀ z ≥ t, ∀ k, 1 ≤ k → k ≤ q z+2 →
    ∃ tag₀ : PairCount.Side (J z) → Slot (q z) → Fin (L z),
      z^d * (allEdges (Z z k) (Varying.positive q z) k tag₀).card ≤ Fintype.card (J z)^2

theorem Cross.few (ok : Cross q L Z) : FewPairs q L Z := by
  intro d
  obtain ⟨t,le⟩ := ok d
  refine ⟨t,fun z late k pos cap ↦ ?_⟩
  obtain ⟨tag₀,small⟩ := le z late k pos cap
  exact ⟨tag₀,(Nat.mul_le_mul_left _ (card_le_card (sub_edges ..))).trans small⟩

theorem Cross.rare (pm : PolyBound m) (pq : PolyBound q) (pl : PolyBound L)
    (run : PairCount.BothReal q Z) (ok : Cross q L Z) :
    ∀ d, Few q Z d (conflict m q) := by
  obtain ⟨b,n,fee⟩ := pl.mul ((pm.add (PolyBound.const 1)).add (pq.add (PolyBound.const 1)))
  intro d
  obtain ⟨t,low⟩ := ok (d*2+b)
  refine ⟨max n t,fun z hz k pos cap bit ↦ ?_⟩
  obtain ⟨hn,ht⟩ := max_le_iff.mp hz
  obtain ⟨tag₀,small⟩ := low z ht k pos cap
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [mul_pow]
  rw [pow_add,pow_mul,mul_assoc] at small
  exact (Nat.mul_le_mul_left _ ((self_le (Z z k) (Varying.positive q z) k
    tag₀ (run z k) bit).trans (Nat.mul_le_mul_right _ (fee z hn)))).trans small

theorem Cross.balanced (pm : PolyBound m) (pq : PolyBound q) (pl : PolyBound L)
    (run : PairCount.BothReal q Z) (ok : Cross q L Z) : Panel.Balanced q Z := by
  intro d
  obtain ⟨t,le⟩ := ok.rare pm pq pl run d
  exact ⟨t,fun z hz k pos cap ↦ Panel.distance_le _ (le z hz k pos cap)⟩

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
