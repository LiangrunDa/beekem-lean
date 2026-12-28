module

public import Proofs.BeeKEM.Security.SelectLevelsFoldForkLoss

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

theorem least_loss [Fintype I] (U : I → Transcript (User M)) (p : 0 < u)
    (k Q l : Nat) (allHits : Bool) :
    ∃ F₀ : Fin l → Mask M Q, ∀ F₁ : Fin l → Mask M Q,
      (losses U p k allHits F₀).card ≤ (losses U p k allHits F₁).card := by
  classical
  let good := fun n ↦ ∃ F₀ : Fin l → Mask M Q, (losses U p k allHits F₀).card = n
  have ex : ∃ n, good n := ⟨_,fun _ ↦ ⟨fun _ ↦ false,fun _ ↦ false⟩,rfl⟩
  obtain ⟨F₀,eq⟩ := Nat.find_spec ex
  exact ⟨F₀,fun F₁ ↦ eq.trans_le (Nat.find_min' ex ⟨F₁,rfl⟩)⟩

variable {J : Nat → Type} {Z : ∀ z, Nat → J z → Pair (m z)}
    {W : Attention.Law m} {A₀ : PublicEvent m}

variable [∀ z, Fintype (J z)]

open Typical.Balance (conflict)
open Typical.Balance.Coverage (misses Tracks)
open Attention (mass)

variable {height₀ : Nat → Nat} {plan : Books m q L}

def SparseLoss (Z : ∀ z, Nat → J z → Pair (m z)) (allHits : Bool) (plan : Books m q L) :=
  ∀ a : Nat, ∃ t : Nat, ∀ z ≥ t, ∀ k, 1 ≤ k → k ≤ q z+2 →
    z^a * (losses (traceAt (Z z k)) (Varying.positive q z) k allHits (plan z k)).card ≤
      Fintype.card (J z)

theorem SparseLoss.rare (low : SparseLoss Z allHits plan) : Rare Z plan := by
  intro a
  obtain ⟨t,le⟩ := low a
  exact ⟨t,fun z hz k pos cap ↦ (Nat.mul_le_mul_left _
    (card_le_card (missed_more ..))).trans (le z hz k pos cap)⟩

theorem sparse_false : SparseLoss Z false plan ↔ Rare Z plan := by
  simp only [SparseLoss,extra,Rare]

theorem SparseLoss.few (low : SparseLoss Z true plan) (run : PairCount.BothReal q Z) :
    ∀ d, Few q Z d (conflict m q) := by
  intro a
  obtain ⟨t,le⟩ := low a
  exact ⟨t,fun z hz k pos cap b ↦ (Nat.mul_le_mul_left _
    (obstruction_le _ _ _ _ (run z k) b)).trans (le z hz k pos cap)⟩

theorem sparse_true (run : PairCount.BothReal q Z) :
    SparseLoss Z true plan ↔ Rare Z plan ∧ ∀ d, Few q Z d (conflict m q) := by
  refine ⟨fun ok ↦ ⟨ok.rare,ok.few run⟩,?_⟩
  rintro ⟨low,small⟩ a
  obtain ⟨s,le⟩ := low (a+1)
  obtain ⟨t,few⟩ := small (a+1)
  refine ⟨max 3 (max s t),fun z hz k pos cap ↦ ?_⟩
  obtain ⟨big,hs⟩ := max_le_iff.mp hz
  obtain ⟨late,more⟩ := max_le_iff.mp hs
  have one := le z late k pos cap
  have two := few z more k pos cap true
  have three := few z more k pos cap false
  have bound := Nat.mul_le_mul_left (z^(a+1)) (losses_le (Z z k) (Varying.positive q z) k (plan z k))
  rw [mul_add,mul_add] at bound
  have trip := bound.trans (Nat.add_le_add one (Nat.add_le_add two three))
  rw [pow_succ,mul_comm (z^a),mul_assoc] at trip
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 3)
  exact (Nat.mul_le_mul_right _ big).trans (trip.trans_eq (by omega))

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
