module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPeelColor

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

variable [Fintype I]

def links (U : I → Transcript (User M)) (p : 0 < u) (Q k : Nat) (allHits : Bool)
    (e : Nat) : Coord M Q → Coord M Q → Prop :=
  graph (asks U p k) (Rank.sample U p Q k allHits) e

theorem cover (ok : Solves (links U p Q k allHits e) l) :
    ∃ F₀ : Fin l → Mask M Q, (losses U p k allHits F₀).card ≤ Rank.size M Q ^ 2 * e := by
  unfold links at ok
  obtain ⟨D,cheap,few⟩ := ok.cover
  rw [card_coord] at few
  exact Pieces.encode cheap few

theorem lift {I' : Type} [Fintype I'] {U' : I' → Transcript (User M)}
    (more : ∀ x, ∃ y, U' y = U x) (ok : Solves (links U' p Q k allHits 0) l) :
    Solves (links U p Q k allHits 0) l := by
  refine ok.mono ?_ le_rfl
  intro v w edge
  obtain ⟨x,i,h,on,off⟩ := edge_zero.mp edge
  obtain ⟨y,eq⟩ := more x
  exact edge_zero.mpr ⟨y,i,by rw [eq]; exact ⟨h,on,off⟩⟩

theorem colored {W : Type} [Fintype W] (color : Coord M Q → W)
    (split : ∀ x (i : Slot Q), score allHits p k i (U x) →
      ∀ v w, value (TracePlan.required p i (U x)).leaves v = true →
        Labeling.permitted k (U x) w = false → color v ≠ color w) :
    Solves (links U p Q k allHits 0) (2^Fintype.card W) := by
  apply Removal.coloring color
  intro v w edge
  obtain ⟨x,i,hit,on,off⟩ := edge_zero.mp edge
  exact split x i hit v w on off

theorem light (few : Light (links U p Q k allHits e) univ l)
    (no : ∀ v, ¬ links U p Q k allHits e v v) :
    Solves (links U p Q k allHits e) (Rank.size M Q * l + 1) := by
  simpa only [card_coord] using few.solve no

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
