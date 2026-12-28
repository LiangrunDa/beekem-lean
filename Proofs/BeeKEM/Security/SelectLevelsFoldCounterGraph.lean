module

public import Proofs.BeeKEM.Security.SelectLevelsFoldCounterRate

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

namespace Counters

open RunBook.Restriction.Personal (Addr request policy preserved fit_iff)
open PairCount (traceAt)
open Twin.Rank (score sample_iff)
open Branching (fits)
variable {U : I → Transcript (User M)} {e : Nat} {allHits : Bool}
    {B₁ : Fin l → Addr M Q → Bool} {D₁ : Finset (Addr M Q → Bool)}

open Branching.Removal (Solves Light)
open Branching.Components (graph)

variable [Fintype I]

abbrev area (M Q : Nat) := (M+1)*(Q+2)

theorem volume : Fintype.card (Addr M Q) = area M Q := by
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]

def links (U : I → Transcript (User M)) (p : 0 < u) (Q k : Nat) (allHits : Bool)
    (e : Nat) :=
  graph (asks U p k) (Twin.Rank.sample U p Q k allHits) e

theorem edge {v w : Addr M Q} :
    links U p Q k allHits 0 v w ↔
      ∃ x, ∃ i : Slot Q, Twin.Rank.score allHits p k i (U x) ∧
        request p k i (U x) v true ∧ request p k i (U x) w false := by
  rw [links,Branching.Components.exact_graph]
  simp only [Prod.exists,sample_iff,asks]

theorem both (more : ∀ j b, ∃ i, Y i false = Y j b) :
    links (traceAt Y) p Q k allHits 0 = links (fun j ↦ Y j false) p Q k allHits 0 := by
  funext v w
  apply propext
  rw [edge,edge]
  constructor
  · rintro ⟨x,i,h⟩
    obtain ⟨j,eq⟩ := more x.1 x.2
    exact ⟨j,i,by rw [eq]; exact h⟩
  rintro ⟨j,i,h⟩
  exact ⟨(j,false),i,h⟩

theorem graph_bound (ok : Solves (links U p Q k allHits e) l) :
    ∃ D : Finset (Addr M Q → Bool), D.card ≤ l ∧
      (unpaid U p k allHits D).card ≤ area M Q ^ 2 * e := by
  unfold links at ok
  obtain ⟨D,le,small⟩ := ok.cover
  rw [volume] at small
  exact ⟨D,le,small⟩

theorem tree_bound (no : ¬ Branching.tree (asks U p k) e d (Twin.Rank.sample U p Q k allHits)) :
    ∃ D : Finset (Addr M Q → Bool), D.card ≤ Branching.width (area M Q) d ∧
      (unpaid U p k allHits D).card ≤ area M Q ^ d * e := by
  obtain ⟨D,le,small⟩ := Branching.upper no
  rw [volume] at le small
  exact ⟨D,le,small⟩

end Counters

end Panel

end Census

end Choice

end Local

end Certificates

end UniformTests

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
