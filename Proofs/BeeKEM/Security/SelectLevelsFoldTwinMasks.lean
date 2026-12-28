module

public import Proofs.BeeKEM.Security.SelectLevelsFoldTwinClash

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

def mask (T : Finset (Fin l × Coord M Q)) (j : Fin l) : Mask M Q where
  initial x := decide ((j,Sum.inl x) ∈ T)
  row i := decide ((j,Sum.inr i) ∈ T)

def bitsOf (F₀ : Fin l → Mask M Q) :=
  univ.filter fun x : Fin l × Coord M Q ↦ value (F₀ x.1) x.2 = true

theorem bitsOf_iff (F₀ : Fin l → Mask M Q) (x : Fin l × Coord M Q) :
    x ∈ bitsOf F₀ ↔ value (F₀ x.1) x.2 = true :=
  mem_filter.trans (and_iff_right (mem_univ _))

theorem decode (F₀ : Fin l → Mask M Q) : mask (bitsOf F₀) = F₀ := by
  funext j
  unfold mask
  conv_rhs => rw [← show Mask.mk (F₀ j).initial (F₀ j).row = F₀ j from rfl]
  congr 1 <;> funext i <;> apply Bool.eq_iff_iff.mpr <;> rw [decide_eq_true_eq] <;>
    rw [bitsOf_iff] <;> rfl

theorem value_iff (T : Finset (Fin l × Coord M Q)) (j : Fin l) (v : Coord M Q) :
    value (mask T j) v = true ↔ (j,v) ∈ T := by
  cases v <;> simp [mask,value]

theorem fit_iff (T : Finset (Fin l × Coord M Q)) (x : PairCount.Side I) :
    Biclique.Fits (takeAt Y p k tag₀) (banAt Y p k tag₀) T x ↔
      ∀ i, activeAt Y p k x i →
        Covers (mask T (tag₀ x i)) p k i (traceAt Y x) := by
  constructor
  · intro ok i h
    have take (v : Coord M Q) (on : value (TracePlan.required p i (traceAt Y x)).leaves v = true) :
        value (mask T (tag₀ x i)) v = true :=
      (value_iff ..).mpr ((ok (tag₀ x i,v)).1 ⟨i,h,rfl,on⟩)
    refine ⟨Labeling.wallet_iff_permitted.mpr ?_,fun b ↦ take (.inl b),fun j ↦ take (.inr j)⟩
    intro v on
    rw [← Bool.not_eq_false]
    exact fun bad ↦ (ok (tag₀ x i,v)).2 ⟨i,h,rfl,bad⟩ ((value_iff ..).mp on)
  intro use v
  constructor
  · rintro ⟨i,h,tag,on⟩
    have yes := (value_iff ..).mp ((use i h).2.atCoord v.2 on)
    rwa [tag] at yes
  rintro ⟨i,h,tag,off⟩ mem
  have yes : (tag₀ x i,v.2) ∈ T := by rwa [tag]
  exact Bool.noConfusion ((Labeling.wallet_iff_permitted.mp (use i h).1 v.2
    ((value_iff ..).mpr yes)).symm.trans off)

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
