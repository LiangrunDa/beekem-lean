module

public import Proofs.BeeKEM.Security.SelectLevelsFoldTwinPool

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

section
variable [Fintype I] {W₀ : Concentration.Weights (Transcript (User M))}
    {s : (Transcript (User M) → Prop) → ℝ}

theorem card_both (Y : I → Pair M) (p : 0 < u) (k : Nat) (F₀ : Fin l → Mask M Q) :
    (lossSet Y p k F₀).card =
      (yes (mark Y (missing F₀ p k) true)).card + (yes (mark Y (missing F₀ p k) false)).card := by
  classical
  rw [lossSet,Finset.card_filter,Fintype.sum_prod_type]
  simp only [yes,card_filter,Fintype.sum_bool,traceAt,
    marked,sum_add_distrib]
  congr 1

theorem weight (H : Exact n Y W₀ s) (p : 0 < u) (k : Nat) (F₀ : Fin l → Mask M Q) :
    W₀.value (missing F₀ p k) =
      Registration.active n (ENNReal.ofReal ((lossSet Y p k F₀).card / (Fintype.card I : ℝ))) := by
  rw [H.mass,card_both,Nat.cast_add,add_div,portion,portion,
    ENNReal.ofReal_add (by positivity) (by positivity)]

theorem by_count (H : Exact n Y W₀ s) (pos : 0 < Fintype.card I) (F₀ : Fin l → Mask M Q)
    (small : z^d * (lossSet Y p k F₀).card ≤ Fintype.card I) :
    (z : ℝ≥0∞)^d * W₀.value (missing F₀ p k) ≤ 1 := by
  rw [weight H,Registration.active]
  split
  · simp
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ z),
    ← ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_le_one,← mul_div_assoc,
    div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast small

end

variable {J : Nat → Type} {Z : ∀ z, Nat → J z → Pair (m z)}
    {W : Attention.Law m} {A₀ : PublicEvent m}

variable [∀ z, Fintype (J z)]

open Typical.Balance (conflict)
open Typical.Balance.Coverage (misses Tracks)
open Attention (mass)

theorem Rare.accuracy {F₀ : Books m q L} (low : Rare Z F₀)
    (exactRows : ∀ z k, Exact (bits z) (Z z k) (W z k) (g z k))
    (cards : ∀ z, 0 < Fintype.card (J z)) (d : Nat) :
    Accuracy d (mass q W (fun z k ↦ missing (F₀ z k) (Varying.positive q z) k)) := by
  obtain ⟨t,le⟩ := low d
  exact ⟨t,fun z hz k pos ↦ by_count (exactRows z (clipped q z k)) (cards z) _
    (le z hz _ (clipped_pos q z pos) (clipped_le q z k))⟩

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
