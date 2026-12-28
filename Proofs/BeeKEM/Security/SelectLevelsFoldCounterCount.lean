module

public import Proofs.BeeKEM.Security.SelectLevelsFoldCounterMenu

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

variable [Fintype I] {W₀ : Concentration.Weights (Transcript (User M))}
    {s₀ : (Transcript (User M) → Prop) → ℝ}

noncomputable def bad (Y : I → Pair M) (a : Transcript (User M) → Prop) :
    Finset (PairCount.Side I) := by
  classical
  exact univ.filter fun x ↦ a (traceAt Y x)

theorem mem_bad {x : PairCount.Side I} : x ∈ bad Y a ↔ a (traceAt Y x) := by
  classical
  simp [bad]

theorem card_bad (Y : I → Pair M) (a : Transcript (User M) → Prop) :
    (bad Y a).card =
      (yes (mark Y a true)).card + (yes (mark Y a false)).card := by
  classical
  rw [bad,Finset.card_filter,Fintype.sum_prod_type]
  simp only [yes,card_filter,Fintype.sum_bool,traceAt,marked,sum_add_distrib]
  congr 1

theorem measure (H : Exact n Y W₀ s₀) (pos : 0 < Fintype.card I)
    (small : z^d * (bad Y a).card ≤ Fintype.card I) :
    (z : ℝ≥0∞)^d * W₀.value a ≤ 1 := by
  have eq : W₀.value a =
      Registration.active n (ENNReal.ofReal ((bad Y a).card / (Fintype.card I : ℝ))) := by
    rw [H.mass,card_bad,Nat.cast_add,add_div,portion,portion,
      ENNReal.ofReal_add (by positivity) (by positivity)]
  rw [eq,Registration.active]
  split
  · simp
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ z),
    ← ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_le_one,← mul_div_assoc,
    div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast small

theorem project (sub : ∀ x, a (traceAt Y x) →
    ∃ i, (x,i) ∈ unpaid (traceAt Y) p k allHits D₁) :
    (bad Y a).card ≤ (unpaid (traceAt Y) p k allHits D₁).card := by
  classical
  refine le_trans (card_le_card ?_) (card_image_le (f := Prod.fst))
  intro x hx
  obtain ⟨i,hi⟩ := sub x (mem_bad.mp hx)
  exact mem_image.mpr ⟨(x,i),hi,rfl⟩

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
