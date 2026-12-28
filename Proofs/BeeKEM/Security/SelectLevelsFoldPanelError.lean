module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPanelEquivalence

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

section
variable [Fintype I] {W₀ : Concentration.Weights (Transcript (User M))}
    {s : (Transcript (User M) → Prop) → ℝ}

theorem piece (H : Exact n Y W₀ s) (add : Additive s)
    (run : ∀ j, Replay.RealLog Q p k (Y j false)) (D : Plan M Q c) :
    s (D.rest p k) - s (obstruction p Q k) = margin (mark Y (extra D p k)) := by
  rw [← H.signed,sub_eq_iff_eq_add,← add.2 (extra D p k) (obstruction p Q k)
    (fun _ bad more ↦ more.2 bad),H.signed,H.signed]
  apply congrArg margin
  funext b i
  obtain ⟨j,eq⟩ := H.covered i b
  apply Bool.eq_iff_iff.mpr
  rw [marked,marked,← eq]
  by_cases bad : obstruction p Q k (Y j false)
  · exact iff_of_true (obstructed (run j) D bad) (.inr bad)
  simp only [extra,bad,not_false_eq_true,and_true,or_false]

theorem distance_le (f : Bool → I → Bool) {a d : Nat}
    (low : ∀ b, a * (yes (f b)).card ≤ d) : a * Tally.distance f ≤ d := by
  unfold Tally.distance
  rcases le_total (yes (f true)).card (yes (f false)).card with le|le
  · rw [Nat.dist_eq_sub_of_le le]
    exact (Nat.mul_le_mul_left a (Nat.sub_le ..)).trans (low false)
  rw [Nat.dist_eq_sub_of_le_right le]
  exact (Nat.mul_le_mul_left a (Nat.sub_le ..)).trans (low true)

end

variable {J : Nat → Type} {Z : ∀ z, Nat → J z → Pair (m z)}
    {W : Attention.Law m} {A₀ : PublicEvent m}

variable [∀ z, Fintype (J z)]

variable (exactRows : ∀ z k, Exact (bits z) (Z z k) (W z k) (g z k))
    (add : ∀ z k, Additive (g z k)) (run : Realized q Z)
    (cards : ∀ z, 0 < Fintype.card (J z))

def loss (g : Score m) (q : Nat → Nat) : Amount :=
  fun z k ↦ g z k (Typical.Balance.conflict m q z k)

def balance (g : Score m) (D : Plans m q L) : Amount :=
  fun z k ↦ g z k (rest D z k)

include exactRows add run cards in
theorem Few.control {D : Plans m q L} (few : Few q Z d (omitted D)) :
    Accuracy d (magnitude fun z k ↦
      balance g D z (clipped q z k) - loss g q z (clipped q z k)) := by
  obtain ⟨l,le⟩ := few
  refine ⟨l,fun z hz k pos ↦ ?_⟩
  let j := clipped q z k
  change (z : ℝ≥0∞)^d * ENNReal.ofReal |g z j ((D z j).rest (Varying.positive q z) j) -
    g z j (obstruction (Varying.positive q z) (q z) j)| ≤ 1
  rw [piece (exactRows z j) (add z j) (run z j),Tally.numeric _ (cards z)]
  exact distance_le _ (le z hz j (clipped_pos q z pos) (clipped_le q z k))

end Panel

end Census

end Choice

end Local

end Certificates

end UniformTests

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
