module

public import Proofs.BeeKEM.Security.SelectLevelsFoldBlockSeparate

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

variable {J : Nat → Type} {Z : ∀ z, Nat → J z → Pair (m z)}
    {W : Attention.Law m} {A₀ : PublicEvent m}

variable [∀ z, Fintype (J z)]

open Typical.Balance (conflict)
open Typical.Balance.Coverage (misses Tracks)
open Attention (mass)

variable {height₀ : Nat → Nat} {plan : Books m q L}

def Separate (q L : Nat → Nat) (allHits : Bool) (Z : ∀ z, Nat → J z → Pair (m z)) :=
  ∀ a : Nat, ∃ t : Nat, ∀ z ≥ t, ∀ k, 1 ≤ k → k ≤ q z+2 →
    ∃ e, z^a * e ≤ Fintype.card (J z) ∧
      separate (traceAt (Z z k)) (Varying.positive q z) (q z) k allHits e (L z)

def total (m q L : Nat → Nat) (z : Nat) := Rank.size (m z) (q z)*L z+1

theorem number (pm : PolyBound m) (pq : PolyBound q) :
    PolyBound (fun z ↦ Rank.size (m z) (q z)) :=
  (pm.add (PolyBound.const 1)).add (pq.add (PolyBound.const 1))

theorem poly (pm : PolyBound m) (pq : PolyBound q) (pl : PolyBound L) :
    PolyBound (total m q L) :=
  ((number pm pq).mul pl).add (PolyBound.const 1)

theorem of_books (pq : PolyBound q) (low : SparseLoss Z allHits plan) :
    Separate q L allHits Z := by
  obtain ⟨b,n,fee⟩ := pq.add (PolyBound.const 1)
  intro a
  obtain ⟨t,le⟩ := low (a+b)
  refine ⟨max n t,fun z hz k pos cap ↦ ?_⟩
  obtain ⟨hn,ht⟩ := max_le_iff.mp hz
  refine ⟨_,?_,split _ _ _ _ (plan z k)⟩
  have bound := le z ht k pos cap
  rw [pow_add,mul_assoc] at bound
  rw [mul_comm _ (q z + 1)]
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (fee z hn))).trans bound

theorem Separate.books (low : Separate q L allHits Z) (pm : PolyBound m) (pq : PolyBound q) :
    ∃ F₁ : Books m q (total m q L), SparseLoss Z allHits F₁ := by
  choose plan best using fun z k ↦ least_loss (traceAt (Z z k)) (Varying.positive q z) k (q z)
    (total m q L z) allHits
  have n := number pm pq
  obtain ⟨b,w,cost⟩ := (n.mul n).add n
  refine ⟨plan,fun a ↦ ?_⟩
  obtain ⟨t,few⟩ := low (a+b)
  refine ⟨max w t,fun z hz k pos cap ↦ ?_⟩
  obtain ⟨hn,ht⟩ := max_le_iff.mp hz
  obtain ⟨e,le,localOk⟩ := few z ht k pos cap
  obtain ⟨F,miss⟩ := join localOk
  rw [pow_add,mul_assoc] at le
  rw [sq] at miss
  exact (Nat.mul_le_mul_left _ (((best z k F).trans miss).trans
    (Nat.mul_le_mul_right e (cost z hn)))).trans le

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
