module

public import Proofs.BeeKEM.Security.SelectLevelsFoldBlockLocal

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

variable [Fintype I]

noncomputable def tables (F₀ : Fin l → Mask M Q) : Finset (Coord M Q → Bool) := by
  classical
  exact univ.image fun j ↦ value (F₀ j)

theorem tables_iff {f : Coord M Q → Bool} : f ∈ tables F₀ ↔ ∃ j, value (F₀ j) = f := by
  classical
  simp [tables]

theorem table_count (F₀ : Fin l → Mask M Q) : (tables F₀).card ≤ l := by
  classical
  exact card_image_le.trans_eq (by rw [card_univ,Fintype.card_fin])

theorem single_iff {x : I} {i : Slot Q} :
    (x,i) ∈ Branching.missed (asks U p k) (sample U p Q k allHits) (tables F₀) ↔
      score allHits p k i (U x) ∧ ¬ ∃ j, Covers (F₀ j) p k i (U x) := by
  rw [Branching.mem_missed,sample_iff]
  apply and_congr_right'
  apply not_congr
  constructor
  · rintro ⟨f,hf,ok⟩
    obtain ⟨j,rfl⟩ := tables_iff.mp hf
    exact ⟨j,(fits_iff _ (x,i)).mp ok⟩
  rintro ⟨j,ok⟩
  exact ⟨_,tables_iff.mpr ⟨j,rfl⟩,(fits_iff _ (x,i)).mpr ok⟩

theorem count (U : I → Transcript (User M)) (p : 0 < u) (k : Nat) (allHits : Bool)
    (F₀ : Fin l → Mask M Q) :
    (Branching.missed (asks U p k) (sample U p Q k allHits) (tables F₀)).card ≤
      (losses U p k allHits F₀).card * (Q+1) := by
  have sub : Branching.missed (asks U p k) (sample U p Q k allHits) (tables F₀) ⊆
      losses U p k allHits F₀ ×ˢ (univ : Finset (Slot Q)) := by
    rintro ⟨x,i⟩ h
    exact mem_product.mpr ⟨losses_iff.mpr ⟨i,single_iff.mp h⟩,mem_univ _⟩
  exact (card_le_card sub).trans_eq (by rw [card_product,card_univ,Fintype.card_fin])

theorem encode (cheap : D₀.card ≤ l)
    (few : (Branching.missed (asks U p k) (sample U p Q k allHits) D₀).card ≤ e) :
    ∃ F₀ : Fin l → Mask M Q, (losses U p k allHits F₀).card ≤ e := by
  classical
  obtain ⟨f,surj⟩ := PartialCover.enumerate D₀ cheap
  refine ⟨fun j ↦ Rank.read (f j),le_trans (card_le_card ?_)
    ((card_image_le (f := Prod.fst)).trans few)⟩
  intro x h
  obtain ⟨i,hit,away⟩ := losses_iff.mp h
  refine mem_image.mpr ⟨(x,i),Branching.mem_missed.mpr ⟨sample_iff.mpr hit,?_⟩,rfl⟩
  rintro ⟨g,mem,ok⟩
  obtain ⟨j,eq⟩ := surj g mem
  subst g
  exact away ⟨j,(fits_iff _ (x,i)).mp ok⟩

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
