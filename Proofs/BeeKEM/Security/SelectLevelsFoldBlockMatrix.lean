module

public import Proofs.BeeKEM.Security.SelectLevelsFoldBlockLoop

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

def sparseMatrix (U : I → Transcript (User M)) (p : 0 < u) (Q k : Nat) (allHits : Bool)
    (e l : Nat) :=
  Components.Compact (asks U p k) (sample U p Q k allHits) e l

theorem sparseMatrix.split (ok : sparseMatrix U p Q k allHits e l) :
    separate U p Q k allHits ((Rank.size M Q+1)*e) l := by
  have h := Components.Compact.localize ok
  rw [card_coord] at h
  exact h

theorem edge_zero {v w : Coord M Q} :
    graph (asks U p k) (sample U p Q k allHits) 0 v w ↔
      ∃ x, ∃ i : Slot Q, score allHits p k i (U x) ∧
        value (TracePlan.required p i (U x)).leaves v = true ∧
        Labeling.permitted k (U x) w = false := by
  rw [Components.exact_graph]
  simp only [Prod.exists,sample_iff,asks]

theorem lift {I' : Type} [Fintype I'] {U' : I' → Transcript (User M)}
    (more : ∀ x, ∃ y, U' y = U x) (ok : sparseMatrix U' p Q k allHits 0 l) :
    sparseMatrix U p Q k allHits 0 l := by
  have le : ∀ v w, graph (asks U p k) (sample U p Q k allHits) 0 v w →
      graph (asks U' p k) (sample U' p Q k allHits) 0 v w := by
    intro v w h
    obtain ⟨x,i,hit,on,off⟩ := edge_zero.mp h
    obtain ⟨y,eq⟩ := more x
    exact edge_zero.mpr ⟨y,i,by rw [eq]; exact ⟨hit,on,off⟩⟩
  intro v
  exact ⟨fun h ↦ (ok v).1 (le v v h),
    (Nat.pow_le_pow_right (by decide : 0 < 2)
      (card_le_card (Components.block_mono le v))).trans (ok v).2⟩

theorem both_iff (more : ∀ i b, ∃ j, Y j false = Y i b) :
    sparseMatrix (traceAt Y) p Q k allHits 0 l ↔
      sparseMatrix (fun j ↦ Y j false) p Q k allHits 0 l :=
  ⟨lift (fun j ↦ ⟨(j,false),rfl⟩),lift (fun x ↦ more x.1 x.2)⟩

theorem extra_iff (run : ∀ x, Replay.RealLog Q p k (U x)) :
    sparseMatrix U p Q k false e l ↔ small U p Q k false e l := by
  refine ⟨fun h v ↦ (h v).2,fun le v ↦ ⟨?_,le v⟩⟩
  intro h
  obtain ⟨x,i,hit,on,off⟩ := edge_zero.mp (lt_of_le_of_lt (Nat.zero_le _) h)
  have ok : Cuts.Full p k i (U x) := by
    by_contra bad
    exact (hit.1.resolve_left (by decide)) ⟨i,hit.2,Native.present_of_hit (run x) hit.2,bad⟩
  exact safe (x := (x,i)) (U := U) ok v on off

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
