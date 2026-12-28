module

public import Proofs.BeeKEM.Security.SelectLevelsFoldForkShallow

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

variable {J : Nat → Type} {Z : ∀ z, Nat → J z → Pair (m z)}
    {W : Attention.Law m} {A₀ : PublicEvent m}

variable [∀ z, Fintype (J z)]

open Typical.Balance (conflict)
open Typical.Balance.Coverage (misses Tracks)
open Attention (mass)

variable {height₀ : Nat → Nat} {plan : Books m q L}

theorem SparseLoss.shallow (low : SparseLoss Z allHits plan) (pq : PolyBound q)
    (large : ∀ z, L z < 2^height₀ z) : Shallow q height₀ allHits Z := by
  obtain ⟨b,n,fee⟩ := pq.add (PolyBound.const 1)
  intro a
  obtain ⟨t,le⟩ := low (a+b)
  refine ⟨max n t,fun z hz k pos cap ↦ ?_⟩
  obtain ⟨hn,ht⟩ := max_le_iff.mp hz
  let e := (losses (traceAt (Z z k)) (Varying.positive q z) k allHits (plan z k)).card
  refine ⟨e*(q z+1),?_,fun bad ↦ (large z).not_ge (necessary (F₀ := plan z k) bad le_rfl)⟩
  have bound := le z ht k pos cap
  rw [pow_add,mul_assoc] at bound
  rw [mul_comm e]
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (fee z hn))).trans bound

theorem Shallow.pairs (ok : Shallow q height₀ allHits Z) (pay : PolyBound (budget m q height₀)) :
    FewPairs q (budget m q height₀) Z := by
  obtain ⟨_,low⟩ := ok.books pay
  exact low.rare.few (positive m q height₀)

theorem Shallow.cross (ok : Shallow q height₀ true Z) (pm : PolyBound m) (pq : PolyBound q)
    (pay : PolyBound (budget m q height₀)) (run : PairCount.BothReal q Z) :
    Cross q (budget m q height₀) Z := by
  obtain ⟨F,low⟩ := ok.books pay
  exact (cross_books pm pq pay (positive m q height₀) run).mpr ⟨⟨F,low.rare⟩,low.few run⟩

theorem pairs_depth (pm : PolyBound m) (pq : PolyBound q) (pl : PolyBound L)
    (low : FewPairs q L Z) : Shallow q (fun z ↦ Nat.clog 2 (L z+1)) false Z := by
  obtain ⟨F,few⟩ := low.rare pm pq pl
  exact (sparse_false.mpr few).shallow pq (fun z ↦ Nat.le_pow_clog (by decide) _)

theorem cross_depth (pm : PolyBound m) (pq : PolyBound q) (pl : PolyBound L)
    (run : PairCount.BothReal q Z) (low : Cross q L Z) :
    Shallow q (fun z ↦ Nat.clog 2 (L z+1)) true Z := by
  obtain ⟨F,few⟩ := low.few.rare pm pq pl
  exact ((sparse_true run).mpr ⟨few,low.rare pm pq pl run⟩).shallow pq
    (fun z ↦ Nat.le_pow_clog (by decide) _)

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
