module

public import Proofs.BeeKEM.Security.SelectLevelsFoldBlockOrder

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

def sorted (U : I → Transcript (User M)) (p : 0 < u) (Q k : Nat) :=
  ∃ r : Coord M Q → Nat, ∀ x (i : Slot Q), Screen.Accept k i.val (U x) →
    ∀ v w, value (TracePlan.required p i (U x)).leaves v = true →
      Labeling.permitted k (U x) w = false → r v < r w

theorem sorted_iff [Fintype I] : sorted U p Q k ↔ sparseMatrix U p Q k true 0 2 := by
  rw [sparseMatrix,Components.two]
  constructor
  · rintro ⟨r,le⟩
    refine ⟨r,fun v w edge ↦ ?_⟩
    obtain ⟨x,i,h,on,off⟩ := edge_zero.mp edge
    exact le x i h.2 v w on off
  rintro ⟨r,le⟩
  exact ⟨r,fun x i hit v w on off ↦ le v w
    (edge_zero.mpr ⟨x,i,⟨Or.inl rfl,hit⟩,on,off⟩)⟩

variable {J : Nat → Type} {Z : ∀ z, Nat → J z → Pair (m z)}
    {W : Attention.Law m} {A₀ : PublicEvent m}

variable [∀ z, Fintype (J z)]

open Typical.Balance (conflict)
open Typical.Balance.Coverage (misses Tracks)
open Attention (mass)

variable {height₀ : Nat → Nat} {plan : Books m q L}

def Ordered (q : Nat → Nat) (Z : ∀ z, Nat → J z → Pair (m z)) :=
  ∀ z k, 1 ≤ k → k ≤ q z+2 →
    sorted (fun j ↦ Z z k j false) (Varying.positive q z) (q z) k

theorem ordered_iff : Ordered q Z ↔ Support q (fun _ ↦ 2) true Z := by
  simp only [Ordered,Support,sorted_iff]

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
