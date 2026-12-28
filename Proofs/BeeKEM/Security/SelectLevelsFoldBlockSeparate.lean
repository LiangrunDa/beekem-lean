module

public import Proofs.BeeKEM.Security.SelectLevelsFoldBlockPoint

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

def separate (U : I → Transcript (User M)) (p : 0 < u) (Q k : Nat) (allHits : Bool)
    (e l : Nat) := Components.Local (asks U p k) (sample U p Q k allHits) e l

def small (U : I → Transcript (User M)) (p : 0 < u) (Q k : Nat) (allHits : Bool)
    (e l : Nat) :=
  ∀ v, 2^(block (graph (asks U p k) (sample U p Q k allHits) e) v).card ≤ l

theorem split (U : I → Transcript (User M)) (p : 0 < u) (k : Nat) (allHits : Bool)
    (F₀ : Fin l → Mask M Q) :
    separate U p Q k allHits ((losses U p k allHits F₀).card*(Q+1)) l :=
  Components.restrict (table_count F₀) (count U p k allHits F₀)

theorem join (ok : separate U p Q k allHits e l) :
    ∃ F₀ : Fin (Rank.size M Q * l + 1) → Mask M Q,
      (losses U p k allHits F₀).card ≤ (Rank.size M Q ^ 2 + Rank.size M Q)*e := by
  obtain ⟨D,le,few⟩ := Components.Local.join ok
  rw [card_coord] at le few
  exact encode le few

omit [Fintype I] in
theorem safe {x : I × Slot Q}
    (ok : Cuts.Full p k x.2 (U x.1)) : consistent (asks U p k) x := by
  have permit := Labeling.wallet_iff_permitted.mp ((TracePlan.full_iff p).mp ok).2
  intro v on off
  exact Bool.noConfusion ((permit v on).symm.trans off)

theorem small.split (low : small U p Q k allHits e l)
    (full : ∀ x (i : Slot Q), score allHits p k i (U x) → Cuts.Full p k i (U x)) :
    separate U p Q k allHits e l :=
  Components.of_small low (fun x hx ↦ safe (full x.1 x.2 (sample_iff.mp hx)))

theorem small.extra (low : small U p Q k false e l)
    (run : ∀ x, Replay.RealLog Q p k (U x)) : separate U p Q k false e l := by
  refine low.split fun x i h ↦ ?_
  by_contra bad
  exact (h.1.resolve_left (by decide)) ⟨i,h.2,Native.present_of_hit (run x) h.2,bad⟩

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
