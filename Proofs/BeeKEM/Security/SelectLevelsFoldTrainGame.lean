module

public import Proofs.BeeKEM.Security.SelectLevelsFoldTrainExtract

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

namespace Frequencies

open Branching
variable {x y : I × Slot Q} {f : Addr M Q → Bool}
variable [Fintype I]

namespace Batches

open Branching.Portions
variable {r₀ : Nat}

def ticket (x : PairCount.Side I × Slot Q) : I := x.1.1

def width (Q : Nat) := 2*(Q+1)

theorem width_pos (Q : Nat) : 0 < width Q := Nat.mul_pos (by decide) (Nat.succ_pos _)

theorem load (Y : I → Pair M) (p : 0 < u) (Q k : Nat) (allHits : Bool) :
    Training.Load ticket (Twin.Rank.sample (traceAt Y) p Q k allHits) (width Q) := by
  classical
  intro j
  let pull := fun t : Bool × Slot Q ↦ ((j,t.1),t.2)
  refine (card_le_card (t := univ.image pull) ?_).trans (card_image_le.trans_eq ?_)
  · rintro ⟨⟨x,b⟩,i⟩ h
    have eq : x = j := (Training.mem_bucket.mp h).2
    exact mem_image.mpr ⟨(b,i),mem_univ _,by rw [eq]⟩
  rw [card_univ,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
  rfl

noncomputable def loss (Y : I → Pair M) (p : 0 < u) (Q k : Nat) (allHits : Bool) (l : Nat) :=
  Training.loss ticket (Twin.Rank.sample (traceAt Y) p Q k allHits)
    (label (traceAt Y) p Q k allHits) l

def passes (Y : I → Pair M) (p : 0 < u) (Q k : Nat) (allHits : Bool) (l r : Nat) :=
  Training.Majority ticket (Twin.Rank.sample (traceAt Y) p Q k allHits)
    (label (traceAt Y) p Q k allHits) l r

theorem one (positive : 0 < Fintype.card I)
    (low : n * loss Y p Q k allHits l ≤ Fintype.card I * Fintype.card I^l) :
    ExistsAt (traceAt Y) p Q k allHits (l*width Q) n (Fintype.card I) := by
  obtain ⟨D,bill,few⟩ := Training.extract positive ticket (valid (traceAt Y) p Q k allHits)
    (load Y p Q k allHits) low
  rw [Frequencies.missed] at few
  exact ⟨D,bill,few⟩

theorem batch (ok : passes Y p Q k allHits l r₀) (large : 2*n*width Q ≤ r₀) :
    ExistsAt (traceAt Y) p Q k allHits (l*width Q) n (Fintype.card I) := by
  obtain ⟨D,bill,few⟩ := Training.Majority.extract ok (valid _ _ _ _ _) (load Y p Q k allHits) large
  rw [Frequencies.missed] at few
  exact ⟨D,bill,few⟩

theorem average (pos : 0 < e) (low : 2*n*(residual (traceAt Y) p Q k allHits
    (Fintype.card I/e)).card ≤ Fintype.card I) :
    let len := Training.length (width Q) n e
    n * loss Y p Q k allHits len ≤ Fintype.card I * Fintype.card I^len :=
  Training.estimate (load Y p Q k allHits) (width_pos _) pos le_rfl low

end Batches

end Frequencies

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
