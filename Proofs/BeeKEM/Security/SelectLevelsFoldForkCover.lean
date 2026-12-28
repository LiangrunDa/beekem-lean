module

public import Proofs.BeeKEM.Security.SelectLevelsFoldForkAsks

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

abbrev size (M Q : Nat) := M+1+(Q+1)

theorem card_coord : Fintype.card (Coord M Q) = size M Q := by
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]

variable [Fintype I]

noncomputable def losses (U : I → Transcript (User M)) (p : 0 < u) (k : Nat)
    (allHits : Bool) (F₀ : Fin l → Mask M Q) : Finset I := by
  classical
  exact univ.filter fun a ↦ fails F₀ p k allHits (U a)

theorem losses_iff {x : I} :
    x ∈ losses U p k allHits F₀ ↔ fails F₀ p k allHits (U x) := by
  classical
  simp [losses]

theorem extra (Y : I → Pair M) (p : 0 < u) (k : Nat) (F₀ : Fin l → Mask M Q) :
    losses (traceAt Y) p k false F₀ = lossSet Y p k F₀ := by
  ext x
  rw [losses_iff,fails_iff,loss_iff]

def forks (U : I → Transcript (User M)) (p : 0 < u) (Q k : Nat) (allHits : Bool) (e d : Nat) :=
  Branching.tree (asks U p k) e d (sample U p Q k allHits)

theorem cover (no : ¬ forks U p Q k allHits e d) :
    ∃ F₀ : Fin (Branching.width (size M Q) d) → Mask M Q,
      (losses U p k allHits F₀).card ≤ size M Q ^ d * e := by
  classical
  obtain ⟨D,le,small⟩ := Branching.upper no
  rw [card_coord] at le small
  obtain ⟨f,surj⟩ := PartialCover.enumerate D le
  refine ⟨fun j ↦ read (f j),le_trans (card_le_card ?_) ((card_image_le (f := Prod.fst)).trans small)⟩
  intro x h
  obtain ⟨i,hit,away⟩ := losses_iff.mp h
  refine mem_image.mpr ⟨(x,i),Branching.mem_missed.mpr ⟨sample_iff.mpr hit,?_⟩,rfl⟩
  rintro ⟨g,mem,ok⟩
  obtain ⟨j,eq⟩ := surj g mem
  subst g
  exact away ⟨j,(fits_iff _ (x,i)).mp ok⟩

theorem necessary (yes : forks U p Q k allHits e d)
    (few : (losses U p k allHits F₀).card * (Q+1) ≤ e) : 2^d ≤ l := by
  classical
  let D := univ.image fun j ↦ value (F₀ j)
  have sub : Branching.missed (asks U p k) (sample U p Q k allHits) D ⊆
      losses U p k allHits F₀ ×ˢ (univ : Finset (Slot Q)) := by
    rintro ⟨x,i⟩ h
    obtain ⟨mem,no⟩ := Branching.mem_missed.mp h
    refine mem_product.mpr ⟨losses_iff.mpr ⟨i,sample_iff.mp mem,?_⟩,mem_univ _⟩
    rintro ⟨j,ok⟩
    exact no ⟨_,mem_image_of_mem _ (mem_univ j),(fits_iff _ _).mpr ok⟩
  have count := card_le_card sub
  rw [card_product,card_univ,Fintype.card_fin] at count
  exact (Branching.lower yes (count.trans few)).trans
    (card_image_le.trans_eq (by rw [card_univ,Fintype.card_fin]))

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
