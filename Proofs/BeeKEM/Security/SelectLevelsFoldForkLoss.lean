module

public import Proofs.BeeKEM.Security.SelectLevelsFoldForkCover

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

theorem width_lt (M Q d : Nat) : Branching.width (size M Q) d < size M Q ^ d := by
  have two : 2 ≤ size M Q := by unfold size; omega
  induction d with
  | zero => simp [Branching.width]
  | succ d ih =>
    rw [Branching.width,pow_succ']
    have h := Nat.mul_le_mul_left (size M Q) ih
    rw [Nat.mul_succ] at h
    omega

variable [Fintype I]

theorem missed_more (Y : I → Pair M) (p : 0 < u) (k : Nat) (allHits : Bool)
    (F₀ : Fin l → Mask M Q) :
    lossSet Y p k F₀ ⊆ losses (traceAt Y) p k allHits F₀ := by
  intro x hx
  obtain ⟨good,i,hit,away⟩ := loss_iff.mp hx
  exact losses_iff.mpr ⟨i,⟨Or.inr good,hit⟩,away⟩

theorem obstruction_le (Y : I → Pair M) (p : 0 < u) (k : Nat) (F₀ : Fin l → Mask M Q)
    (run : ∀ x, Replay.RealLog Q p k (traceAt Y x)) (b : Bool) :
    (yes (mark Y (obstruction p Q k) b)).card ≤ (losses (traceAt Y) p k true F₀).card := by
  apply card_le_card_of_injOn (fun j ↦ (j,b))
  · intro j hj
    obtain ⟨i,h,_,no⟩ := (marked _ _ _ _).mp (mem_filter.mp hj).2
    refine losses_iff.mpr ⟨i,⟨Or.inl rfl,h⟩,?_⟩
    rintro ⟨v,ok⟩
    exact no (Cuts.full_of_cover (run (j,b)) h ok)
  exact fun _ _ _ _ eq ↦ (Prod.mk.inj eq).1

theorem losses_le (Y : I → Pair M) (p : 0 < u) (k : Nat) (F₀ : Fin l → Mask M Q) :
    (losses (traceAt Y) p k true F₀).card ≤ (lossSet Y p k F₀).card +
      ((yes (mark Y (obstruction p Q k) true)).card +
       (yes (mark Y (obstruction p Q k) false)).card) := by
  classical
  let B := fun b ↦ (yes (mark Y (obstruction p Q k) b)).image (fun j ↦ (j,b))
  have sub : losses (traceAt Y) p k true F₀ ⊆ lossSet Y p k F₀ ∪ (B true ∪ B false) := by
    rintro ⟨j,b⟩ h
    obtain ⟨i,hit,away⟩ := losses_iff.mp h
    by_cases bad : obstruction p Q k (Y j b)
    · have mem : (j,b) ∈ B b := mem_image_of_mem _ (mem_filter.mpr
        ⟨mem_univ _,(marked _ _ _ _).mpr bad⟩)
      apply mem_union_right
      cases b
      · exact mem_union.mpr (.inr mem)
      exact mem_union.mpr (.inl mem)
    exact mem_union.mpr (.inl (loss_iff.mpr ⟨bad,i,hit.2,away⟩))
  exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_left
    ((card_union_le ..).trans (Nat.add_le_add card_image_le card_image_le)) _))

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
