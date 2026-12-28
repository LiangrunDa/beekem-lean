module

public import Proofs.BeeKEM.Security.SelectLevelsFoldBlockSeries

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

variable {J : Nat → Type} {Z : ∀ z, Nat → J z → Pair (m z)}
    {W : Attention.Law m} {A₀ : PublicEvent m}

variable [∀ z, Fintype (J z)]

open Typical.Balance (conflict)
open Typical.Balance.Coverage (misses Tracks)
open Attention (mass)

variable {height₀ : Nat → Nat} {plan : Books m q L}

def Feasible (q : Nat → Nat) (allHits : Bool) (Z : ∀ z, Nat → J z → Pair (m z)) :=
  ∃ L, PolyBound L ∧ Separate q L allHits Z

theorem pairs_iff (pm : PolyBound m) (pq : PolyBound q) :
    Feasible q false Z ↔ ∃ L, PolyBound L ∧ FewPairs q L Z := by
  constructor
  · rintro ⟨L,pl,ok⟩
    obtain ⟨_,low⟩ := ok.books pm pq
    exact ⟨total m q L,poly pm pq pl,low.rare.few (fun _ ↦ Nat.succ_pos _)⟩
  rintro ⟨L,pl,ok⟩
  obtain ⟨_,few⟩ := ok.rare pm pq pl
  exact ⟨L,pl,of_books pq (sparse_false.mpr few)⟩

theorem cross_iff (pm : PolyBound m) (pq : PolyBound q) (run : PairCount.BothReal q Z) :
    Feasible q true Z ↔ ∃ L, PolyBound L ∧ Cross q L Z := by
  constructor
  · rintro ⟨L,pl,ok⟩
    obtain ⟨F,low⟩ := ok.books pm pq
    have pay := poly pm pq pl
    exact ⟨_,pay,(cross_books pm pq pay (fun _ ↦ Nat.succ_pos _) run).mpr
      ⟨⟨F,low.rare⟩,low.few run⟩⟩
  rintro ⟨L,pl,ok⟩
  obtain ⟨_,few⟩ := ok.few.rare pm pq pl
  exact ⟨L,pl,of_books pq ((sparse_true run).mpr ⟨few,ok.rare pm pq pl run⟩)⟩

theorem feasible_iff (pm : PolyBound m) (pq : PolyBound q) (run : PairCount.BothReal q Z) :
    Feasible q true Z ↔ Feasible q false Z ∧ ∀ d, Few q Z d (conflict m q) := by
  rw [cross_iff pm pq run,pairs_iff pm pq]
  constructor
  · rintro ⟨L,pl,ok⟩
    exact ⟨⟨L,pl,ok.few⟩,ok.rare pm pq pl run⟩
  rintro ⟨⟨L,pl,low⟩,few⟩
  exact ⟨L,pl,(Twin.cross_iff pm pq pl run).mpr ⟨low,few⟩⟩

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
