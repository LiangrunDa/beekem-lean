module

public import Proofs.BeeKEM.Security.SelectLevelsFoldBicliqueBase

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

namespace PairCount

variable [Fintype I]

theorem backward (Y : I → Pair M) (p : 0 < u) (k : Nat) (B₀ : Plan M Q c)
    (run : ∀ x, Replay.RealLog Q p k (traceAt Y x)) :
    pairs (assign Y p k B₀) ≤ 4 * Fintype.card I *
      ((misses Y p k B₀ true).card + (misses Y p k B₀ false).card) := by
  classical
  let F := fun b ↦ (misses Y p k B₀ b).image (fun j ↦ (j,b))
  let D := assign Y p k B₀
  have inc : Biclique.failures (needs D) (forbids D) ∅ ⊆ F true ∪ F false := by
    rintro ⟨i,b⟩ fail
    have e : extra B₀ p k (Y i b) :=
      by_contra fun h ↦ (Biclique.fail_iff ..).mp fail (fits Y p k B₀ (run (i,b)) h)
    have mem : (i,b) ∈ F b := mem_image_of_mem _ (mem_misses.mpr e)
    cases b
    · exact mem_union.mpr (.inr mem)
    exact mem_union.mpr (.inl mem)
  have le : (Biclique.failures (needs D) (forbids D) ∅).card ≤
      (misses Y p k B₀ true).card + (misses Y p k B₀ false).card :=
    (card_le_card inc).trans ((card_union_le ..).trans (Nat.add_le_add card_image_le card_image_le))
  refine (Biclique.reverse (needs D) (forbids D) ∅).trans (Nat.mul_le_mul ?_ le)
  rw [Fintype.card_prod,Fintype.card_bool]
  exact le_of_eq (by ring)

end PairCount

end Panel

end Census

end Choice

end Local

end Certificates

end UniformTests

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
