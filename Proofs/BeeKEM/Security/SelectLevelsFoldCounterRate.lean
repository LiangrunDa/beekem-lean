module

public import Proofs.BeeKEM.Security.SelectLevelsFoldCounterMiss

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

variable {J : Nat → Type} {Z : ∀ z, Nat → J z → Pair (m z)}
    {W : Attention.Law m} {A₀ : PublicEvent m}

variable [∀ z, Fintype (J z)]

open Typical.Balance (conflict)
open Typical.Balance.Coverage (misses Tracks)
open Attention (mass)

open Typical.Balance.Coverage (Approximation)
variable (pm : PolyBound m) (pq : PolyBound q)
    (exactRows : ∀ z k, Exact (bits z) (Z z k) (W z k) (g z k))
    (cards : ∀ z, 0 < Fintype.card (J z)) (run : PairCount.BothReal q Z)

include pm pq exactRows cards run in
theorem Affordable.approx (low : Affordable q allHits Z) (real : Typical.Actual W q) :
    Approximation W q := by
  rw [Typical.Balance.Coverage.approx_iff real]
  intro d
  obtain ⟨L,pl,plan,t,le⟩ := low d
  refine ⟨menu pm pq pl plan,t,fun z hz k pos ↦ ?_⟩
  let j := clipped q z k
  have lo : 1 ≤ j := clipped_pos q z pos
  have cap : j ≤ q z + 2 := clipped_le q z k
  exact measure (exactRows z j) (cards z) ((Nat.mul_le_mul_left _
    (missed_le (allHits := allHits) pm pq pl plan (Z z j) lo cap (run z j))).trans
      (le z hz j lo cap))

include run in
theorem Affordable.rare (low : Affordable q true Z) : ∀ d, Few q Z d (conflict m q) := by
  intro d
  obtain ⟨_,_,plan,t,le⟩ := low d
  refine ⟨t,fun z hz k pos cap b ↦ ?_⟩
  have count := conflict_le (entries (plan z k)) (run z k)
  rw [card_bad] at count
  refine le_trans (Nat.mul_le_mul_left _ (le_trans ?_ count)) (le z hz k pos cap)
  cases b
  · exact Nat.le_add_left _ _
  exact Nat.le_add_right _ _

include run in
theorem Affordable.balanced (low : Affordable q true Z) : Panel.Balanced q Z := by
  intro d
  obtain ⟨t,le⟩ := low.rare run d
  exact ⟨t,fun z hz k pos cap ↦ Panel.distance_le _ (le z hz k pos cap)⟩

def ExistsAt (U : I → Transcript (User M)) [Fintype I] (p : 0 < u) (Q k : Nat)
    (allHits : Bool) (l a size : Nat) :=
  ∃ D : Finset (Addr M Q → Bool), D.card ≤ l ∧ a * (unpaid U p k allHits D).card ≤ size

theorem affordable_iff :
    Affordable q allHits Z ↔
      ∀ d : Nat, ∃ L, PolyBound L ∧ ∃ t, ∀ z ≥ t, ∀ k, 1 ≤ k → k ≤ q z+2 →
        ExistsAt (traceAt (Z z k)) (Varying.positive q z) (q z) k allHits (L z)
          (z^d) (Fintype.card (J z)) := by
  classical
  constructor
  · intro low d
    obtain ⟨L,pl,plan,t,le⟩ := low d
    refine ⟨L,pl,t,fun z hz k pos cap ↦ ⟨entries (plan z k),?_,le z hz k pos cap⟩⟩
    exact card_image_le.trans_eq (by rw [card_univ,Fintype.card_fin])
  intro low d
  obtain ⟨L,pl,t,le⟩ := low d
  have ex (z k : Nat) : ∃ B : Fin (L z) → Addr (m z) (q z) → Bool,
      z ≥ t → 1 ≤ k → k ≤ q z+2 →
      z^d * (unpaid (traceAt (Z z k)) (Varying.positive q z) k allHits (entries B)).card ≤
        Fintype.card (J z) := by
    by_cases applyNow : z ≥ t ∧ 1 ≤ k ∧ k ≤ q z+2
    · obtain ⟨D,cheap,few⟩ := le z applyNow.1 k applyNow.2.1 applyNow.2.2
      obtain ⟨B,sub⟩ := pad (U := traceAt (Z z k)) (p := Varying.positive q z)
        (k := k) (allHits := allHits) cheap
      exact ⟨B,fun _ _ _ ↦ (Nat.mul_le_mul_left _ (card_le_card sub)).trans few⟩
    exact ⟨fun _ _ ↦ false,fun a b c ↦ (applyNow ⟨a,b,c⟩).elim⟩
  choose plan ok using ex
  exact ⟨L,pl,plan,t,fun z hz k ↦ ok z k hz⟩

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
