module

public import Proofs.BeeKEM.Security.SelectLevelsFoldTrainGame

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

namespace Frequencies

open Branching
variable {x y : I × Slot Q} {f : Addr M Q → Bool}
variable [Fintype I]

namespace Batches

open Branching.Portions
variable {r₀ : Nat}

variable {J : Nat → Type} {Z : ∀ z, Nat → J z → Pair (m z)} [∀ z, Fintype (J z)]

open Phase.Learning.BatchFit.Many.Meter (pow_poly)

def Mean (q : Nat → Nat) (allHits : Bool) (Z : ∀ z, Nat → J z → Pair (m z)) :=
  ∀ W, PolyBound W → ∃ L, PolyBound L ∧ ∃ t, ∀ z ≥ t, ∀ k, 1 ≤ k → k ≤ q z+2 →
    W z * loss (Z z k) (Varying.positive q z) (q z) k allHits (L z) ≤
      Fintype.card (J z) * Fintype.card (J z)^(L z)

def Tested (q : Nat → Nat) (allHits : Bool) (Z : ∀ z, Nat → J z → Pair (m z)) :=
  ∀ R, PolyBound R → ∃ L, PolyBound L ∧ ∃ t, ∀ z ≥ t, ∀ k, 1 ≤ k → k ≤ q z+2 →
    passes (Z z k) (Varying.positive q z) (q z) k allHits (L z) (R z)

theorem width_poly (pq : PolyBound q) : PolyBound (fun z ↦ width (q z)) :=
  (PolyBound.const 2).mul (pq.add (PolyBound.const 1))

theorem length_poly {W : Nat → Nat} (pq : PolyBound q) (pw : PolyBound W) (b : Nat) :
    PolyBound (fun z ↦ Training.length (width (q z)) (W z) (z^b)) := by
  have poly : PolyBound (fun z ↦ z^b) := ⟨b,0,fun _ _ ↦ le_rfl⟩
  exact (poly.mul (width_poly pq)).mul (((PolyBound.const 2).mul pw).mul (width_poly pq))

theorem mean_of_light (pq : PolyBound q) (ok : Light q allHits Z) :
    Mean q allHits Z := by
  intro W pw
  obtain ⟨a,n,le⟩ := (PolyBound.const 2).mul pw
  obtain ⟨b,t,use⟩ := ok a
  refine ⟨_,length_poly pq pw b,max 1 (max n t),fun z hz k pos cap ↦ ?_⟩
  obtain ⟨large,rest⟩ := max_le_iff.mp hz
  obtain ⟨hn,ht⟩ := max_le_iff.mp rest
  exact average (pow_pos large b) ((Nat.mul_le_mul_right _ (le z hn)).trans
    (use z ht k pos cap))

theorem Mean.tested (ok : Mean q allHits Z) (cards : ∀ z, 0 < Fintype.card (J z)) :
    Tested q allHits Z := by
  intro R pr
  obtain ⟨L,pl,t,use⟩ := ok _ ((PolyBound.const 4).mul pr)
  exact ⟨L,pl,t,fun z hz k pos cap ↦ Training.majority (cards z) (use z hz k pos cap)⟩

theorem Tested.affordable (ok : Tested q allHits Z) (pq : PolyBound q) :
    Affordable q allHits Z := by
  rw [affordable_iff]
  intro a
  have pow : PolyBound (fun z ↦ z^a) := ⟨a,0,fun _ _ ↦ le_rfl⟩
  obtain ⟨L,pl,t,use⟩ := ok _ (((PolyBound.const 2).mul pow).mul (width_poly pq))
  exact ⟨_,pl.mul (width_poly pq),t,fun z hz k pos cap ↦ batch (use z hz k pos cap) le_rfl⟩

theorem tested_iff (pq : PolyBound q) (cards : ∀ z, 0 < Fintype.card (J z)) :
    Tested q allHits Z ↔ Affordable q allHits Z :=
  ⟨fun ok ↦ ok.affordable pq,
    fun ok ↦ (mean_of_light pq ((light_iff pq).mpr ok)).tested cards⟩

theorem mean_iff (pq : PolyBound q) (cards : ∀ z, 0 < Fintype.card (J z)) :
    Mean q allHits Z ↔ Tested q allHits Z :=
  ⟨fun ok ↦ ok.tested cards,fun ok ↦ mean_of_light pq ((light_iff pq).mpr (ok.affordable pq))⟩

end Batches

end Frequencies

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
