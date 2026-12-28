module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRichExact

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

namespace Patterns

open Branching
open Phase.Learning.BatchFit.Prune.Filtered
variable {f : Addr M Q → Bool} {x : I × Slot Q}

variable [Fintype I]

noncomputable def rank (U : I → Transcript (User M)) (p : 0 < u) (k : Nat)
    (allHits : Bool) (f : Addr M Q → Bool) (e : Nat) :=
  (Frequent.many (code U p k f) (Twin.Rank.sample U p Q k allHits) e).card

def limited (U : I → Transcript (User M)) (p : 0 < u) (k : Nat)
    (allHits : Bool) (f : Addr M Q → Bool) (e d : Nat) :=
  Frequent.Limited (code U p k f) (Twin.Rank.sample U p Q k allHits) e d

theorem rank_le (ok : limited U p k allHits f e d) :
    rank U p k allHits f e ≤ VCD.bound (area M Q) d := by
  have h := Frequent.Limited.count ok
  rw [volume] at h
  exact h

variable (run : ∀ j, Replay.RealLog Q p k (U j))
include run

theorem use_rank (f : Addr M Q → Bool) (e : Nat) :
    ∃ D : Finset (Addr M Q → Bool), D.card ≤ rank U p k allHits f e ∧
      (unpaid U p k allHits D).card ≤ (failures U p Q k allHits).card +
        (rank U p k allHits f e * area M Q + 1) * e := by
  obtain ⟨D,size,le⟩ := Frequent.cover (asks U p k) (Twin.Rank.sample U p Q k allHits)
    (code U p k f) e
  rw [errors_eq run,volume] at le
  exact ⟨D,size,le⟩

theorem use_dim (ok : limited U p k allHits f e d) :
    ∃ D : Finset (Addr M Q → Bool), D.card ≤ VCD.bound (area M Q) d ∧
      (unpaid U p k allHits D).card ≤ (failures U p Q k allHits).card +
        (area M Q).choose (d+1) * e := by
  obtain ⟨D,size,le⟩ := Frequent.Limited.cover ok (asks U p k)
  rw [errors_eq run,volume] at le
  rw [volume] at size
  exact ⟨D,size,le⟩

omit run in
theorem both (more : ∀ j b, ∃ i, Y i false = Y j b)
    (f : Addr M Q → Bool) :
    (Twin.Rank.sample (traceAt Y) p Q k allHits).image (code (traceAt Y) p k f) =
      (Twin.Rank.sample (fun j ↦ Y j false) p Q k allHits).image
        (code (fun j ↦ Y j false) p k f) := by
  ext S
  constructor
  · intro h
    obtain ⟨⟨⟨x,b⟩,i⟩,m,rfl⟩ := mem_image.mp h
    obtain ⟨j,eq⟩ := more x b
    apply mem_image.mpr
    refine ⟨(j,i),sample_iff.mpr ?_,?_⟩
    · change Twin.Rank.score allHits p k i (Y j false)
      rw [eq]
      exact sample_iff.mp m
    ext a
    simp only [code,Frequent.mem_fill,asks,traceAt,eq]
  intro h
  obtain ⟨⟨x,i⟩,m,rfl⟩ := mem_image.mp h
  have yes := sample_iff.mp m
  exact mem_image.mpr ⟨((x,false),i),sample_iff.mpr yes,rfl⟩

omit run in
theorem rank_zero (more : ∀ j b, ∃ i, Y i false = Y j b)
    (f : Addr M Q → Bool) :
    rank (traceAt Y) p k allHits f 0 = rank (fun j ↦ Y j false) p k allHits f 0 := by
  rw [rank,rank,Frequent.many_zero,Frequent.many_zero,both more]

end Patterns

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
