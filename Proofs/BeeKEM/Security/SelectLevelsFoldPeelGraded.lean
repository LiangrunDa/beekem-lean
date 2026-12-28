module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPeelLow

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

variable {J : Nat → Type} {Z : ∀ z, Nat → J z → Pair (m z)}
    {W : Attention.Law m} {A₀ : PublicEvent m}

variable [∀ z, Fintype (J z)]

open Typical.Balance (conflict)
open Typical.Balance.Coverage (misses Tracks)
open Attention (mass)

variable {height₀ : Nat → Nat} {plan : Books m q L}

def Degrees (q L : Nat → Nat) (allHits : Bool) (Z : ∀ z, Nat → J z → Pair (m z)) :=
  ∀ a : Nat, ∃ t : Nat, ∀ z ≥ t, ∀ k, 1 ≤ k → k ≤ q z+2 →
    ∃ e, z^a * e ≤ Fintype.card (J z) ∧
      let G := links (traceAt (Z z k)) (Varying.positive q z) (q z) k allHits e
      (∀ v, ¬ G v v) ∧ Ranked G univ (L z)

theorem degrees_of_matrix (ok : Matrices q L allHits Z) : Degrees q L allHits Z := by
  intro a
  obtain ⟨t,h⟩ := ok a
  refine ⟨t,fun z hz k pos cap ↦ ?_⟩
  obtain ⟨e,small,compact⟩ := h z hz k pos cap
  have few := Removal.of_compact compact
  exact ⟨e,small,few.1,few.2.ranked⟩

theorem Degrees.low (ok : Degrees q L allHits Z) :
    Low q (Pieces.total m q L) allHits Z := by
  intro a
  obtain ⟨t,h⟩ := ok a
  refine ⟨t,fun z hz k pos cap ↦ ?_⟩
  obtain ⟨e,small,no,ranks⟩ := h z hz k pos cap
  exact ⟨e,small,light ranks.light no⟩

def Palette (q d₀ : Nat → Nat) (Z : ∀ z, Nat → J z → Pair (m z)) :=
  ∀ z k, 1 ≤ k → k ≤ q z+2 → ∃ c : Coord (m z) (q z) → Fin (d₀ z),
    ∀ j (i : Slot (q z)), Screen.Accept k i.val (Z z k j false) →
      ∀ v w, value (TracePlan.required (Varying.positive q z) i (Z z k j false)).leaves v = true →
        Labeling.permitted k (Z z k j false) w = false → c v ≠ c w

theorem Palette.ideal (ok : Palette q L Z) :
    IdealGraph q (fun z ↦ 2^L z) true Z := by
  intro z k pos cap
  obtain ⟨color,good⟩ := ok z k pos cap
  change Solves _ (2 ^ L z)
  rw [← Fintype.card_fin (L z)]
  exact colored color (fun j i hit ↦ good j i hit.2)

theorem Palette.clear (ok : Palette q L Z) (run : Panel.Realized q Z) : Panel.Clear q Z := by
  intro z k pos cap j bad
  obtain ⟨i,h,_,no⟩ := bad
  apply no
  apply Cuts.full_of_cover (F := (TracePlan.required (Varying.positive q z) i (Z z k j false)).leaves)
    (run z k j) h
  refine ⟨Labeling.wallet_iff_permitted.mpr ?_,fun _ ↦ id,fun _ ↦ id⟩
  intro v on
  rw [← Bool.not_eq_false]
  exact fun off ↦ (ok.ideal z k pos cap).no_loop v
    (edge_zero.mpr ⟨j,i,⟨Or.inl rfl,h⟩,on,off⟩)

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
