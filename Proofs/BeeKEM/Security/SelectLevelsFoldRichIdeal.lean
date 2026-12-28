module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRichBudget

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

namespace Patterns

open Branching
open Phase.Learning.BatchFit.Prune.Filtered
variable {f : Addr M Q → Bool} {x : I × Slot Q}

variable {J : Nat → Type} {Z : ∀ z, Nat → J z → Pair (m z)} [∀ z, Fintype (J z)]

open Phase.Learning.BatchFit.Many.Meter (pow_poly)

def Ideal (q L : Nat → Nat) (Z : ∀ z, Nat → J z → Pair (m z)) :=
  ∀ z k, 1 ≤ k → k ≤ q z+2 → ∃ f : Addr (m z) (q z) → Bool,
    rank (fun j ↦ Z z k j false) (Varying.positive q z) k false f 0 ≤ L z

def Missing (q : Nat → Nat) (Z : ∀ z, Nat → J z → Pair (m z)) (d : Nat) :=
  ∀ z k, 1 ≤ k → k ≤ q z+2 → ∃ f : Addr (m z) (q z) → Bool,
    limited (fun j ↦ Z z k j false) (Varying.positive q z) k false f 0 d

theorem Missing.ideal (ok : Missing q Z d) :
    Ideal q (fun z ↦ VCD.bound (area (m z) (q z)) d) Z := by
  intro z k pos cap
  obtain ⟨f,yes⟩ := ok z k pos cap
  exact ⟨f,rank_le yes⟩

theorem Ideal.budget (ok : Ideal q L Z) (pl : PolyBound L)
    (run : PairCount.BothReal q Z) (more : ∀ z k i b, ∃ j, Z z k j false = Z z k i b) :
    Budget q false Z := by
  refine fun _ ↦ ⟨L,pl,0,fun z _ k pos cap ↦ ?_⟩
  obtain ⟨f,le⟩ := ok z k pos cap
  refine ⟨f,0,?_,?_⟩
  · rwa [rank_zero (more z k)]
  simp [no_failures (run z k)]

theorem low_iff (run : PairCount.BothReal q Z) :
    Low q false Z d ↔
      ∀ a : Nat, ∃ t, ∀ z ≥ t, ∀ k, 1 ≤ k → k ≤ q z+2 →
        ∃ (f : Addr (m z) (q z) → Bool) (e : Nat),
          limited (traceAt (Z z k)) (Varying.positive q z) k false f e d ∧
            z^a * e ≤ Fintype.card (J z) := by
  simp only [Low,no_failures (run _ _),card_empty,zero_add]

theorem forced (low : Affordable q allHits Z) :
    ∀ a : Nat, ∃ L, PolyBound L ∧ ∃ t, ∀ z ≥ t, ∀ k, 1 ≤ k → k ≤ q z+2 →
      ∀ (e : Nat) (S : Finset (Addr (m z) (q z))), Fintype.card (J z) ≤ z^a * e →
        0 < z →
        Frequent.Forced (asks (traceAt (Z z k)) (Varying.positive q z) k)
          (Twin.Rank.sample (traceAt (Z z k)) (Varying.positive q z) (q z) k allHits) e S →
        2^S.card ≤ L z := by
  rw [affordable_iff] at low
  intro a
  obtain ⟨L,pl,t,use⟩ := low a
  refine ⟨L,pl,t,fun z hz k pos cap e S le high yes ↦ ?_⟩
  obtain ⟨D,size,few⟩ := use z hz k pos cap
  exact (yes.lower (le_of_mul_le_mul_left (few.trans le) (pow_pos high a))).trans size

end Patterns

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
