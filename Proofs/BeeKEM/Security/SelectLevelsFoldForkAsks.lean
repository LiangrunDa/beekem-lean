module

public import Proofs.BeeKEM.Security.SelectLevelsFoldForkLower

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

def asks (U : I → Transcript (User M)) (p : 0 < u) (k : Nat) (v : Coord M Q) (b : Bool)
    (x : I × Slot Q) :=
  match b with
  | true => value (TracePlan.required p x.2 (U x.1)).leaves v = true
  | false => Labeling.permitted k (U x.1) v = false

def read (f : Coord M Q → Bool) : Mask M Q :=
  ⟨fun x ↦ f (.inl x),fun i ↦ f (.inr i)⟩

theorem read_value (f : Coord M Q → Bool) (v : Coord M Q) : value (read f) v = f v := by
  cases v <;> rfl

theorem fits_iff (f : Coord M Q → Bool) (x : I × Slot Q) :
    fits (asks U p k) f x ↔ Covers (read f) p k x.2 (U x.1) := by
  constructor
  · intro ok
    refine ⟨Labeling.wallet_iff_permitted.mpr ?_,fun b ↦ ok (.inl b) true,fun j ↦ ok (.inr j) true⟩
    intro v on
    rw [read_value] at on
    rw [← Bool.not_eq_false]
    exact fun bad ↦ Bool.noConfusion (on.symm.trans (ok v false bad))
  intro ok v b h
  rw [← read_value f v]
  cases b with
  | false =>
    rw [← Bool.not_eq_true]
    exact fun on ↦ Bool.noConfusion ((Labeling.wallet_iff_permitted.mp ok.1 v on).symm.trans h)
  | true => exact ok.2.atCoord v h

def score (allHits : Bool) (p : 0 < u) (k : Nat) (i : Slot Q) (t : Transcript (User M)) :=
  (allHits = true ∨ ¬ obstruction p Q k t) ∧ Screen.Accept k i.val t

noncomputable def sample [Fintype I] (U : I → Transcript (User M)) (p : 0 < u)
    (Q k : Nat) (allHits : Bool) : Finset (I × Slot Q) := by
  classical
  exact univ.filter fun x ↦ score allHits p k x.2 (U x.1)

theorem sample_iff [Fintype I] {x : I × Slot Q} :
    x ∈ sample U p Q k allHits ↔ score allHits p k x.2 (U x.1) := by
  classical
  simp [sample]

def fails (F₀ : Fin l → Mask M Q) (p : 0 < u) (k : Nat) (allHits : Bool)
    (t : Transcript (User M)) :=
  ∃ i, score allHits p k i t ∧ ¬ ∃ j, Covers (F₀ j) p k i t

theorem fails_iff : fails F₀ p k false t ↔ missing F₀ p k t := by
  unfold fails score missing
  simp only [Bool.false_eq_true,false_or]
  grind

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
