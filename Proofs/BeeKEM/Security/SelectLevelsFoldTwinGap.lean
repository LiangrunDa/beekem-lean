module

public import Proofs.BeeKEM.Security.SelectLevelsFoldTwinCross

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

theorem gap [Fintype I] (Y : I → Pair M) (p : 0 < u) (k : Nat)
    (tag₀ : PairCount.Side I → Slot Q → Fin l) :
    (allEdges Y p k tag₀).card ≤ (edges Y p k tag₀).card + 4 * Fintype.card I *
      ((yes (mark Y (obstruction p Q k) true)).card + (yes (mark Y (obstruction p Q k) false)).card) := by
  classical
  let A := fun b ↦ (yes (mark Y (obstruction p Q k) b)).image (fun i ↦ (i,b))
  let F := A true ∪ A false
  have mem {x : PairCount.Side I} (bad : obstruction p Q k (traceAt Y x)) : x ∈ F := by
    obtain ⟨i,b⟩ := x
    have h : (i,b) ∈ A b := mem_image_of_mem _ (mem_filter.mpr
      ⟨mem_univ _,(marked Y (obstruction p Q k) b i).mpr bad⟩)
    cases b
    · exact mem_union.mpr (.inr h)
    exact mem_union.mpr (.inl h)
  have sub : allEdges Y p k tag₀ ⊆ edges Y p k tag₀ ∪ ((F ×ˢ univ) ∪ (univ ×ˢ F)) := by
    rintro ⟨x,y⟩ hit
    obtain ⟨i,j,hi,hj,eq,no⟩ := (mem_filter.mp hit).2
    by_cases bx : obstruction p Q k (traceAt Y x)
    · exact mem_union.mpr (.inr (mem_union.mpr (.inl (mem_product.mpr ⟨mem bx,mem_univ _⟩))))
    by_cases by' : obstruction p Q k (traceAt Y y)
    · exact mem_union.mpr (.inr (mem_union.mpr (.inr (mem_product.mpr ⟨mem_univ _,mem by'⟩))))
    exact mem_union.mpr (.inl (mem_filter.mpr ⟨mem_univ _,i,j,⟨bx,hi⟩,⟨by',hj⟩,eq,no⟩))
  refine (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_left
    ((card_union_le ..).trans ?_) _))
  rw [card_product,card_product,card_univ,Fintype.card_prod,Fintype.card_bool]
  calc
    _ = 4 * Fintype.card I * F.card := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ ((card_union_le ..).trans
      (Nat.add_le_add card_image_le card_image_le))

theorem gap_cost {n z e r a b w : Nat} (large : 9 ≤ z)
    (le : w ≤ e + 4*n*(a+b)) (easy : r*z*e ≤ n^2) (left : r*z*a ≤ n) (right : r*z*b ≤ n) :
    r*w ≤ n^2 := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < z by omega)
  calc
    _ ≤ z*(r*(e+4*n*(a+b))) := by gcongr
    _ = r*z*e + 4*n*(r*z*a+r*z*b) := by ring
    _ ≤ n^2 + 4*n*(n+n) := by gcongr
    _ = 9*n^2 := by ring
    _ ≤ z*n^2 := by gcongr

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
