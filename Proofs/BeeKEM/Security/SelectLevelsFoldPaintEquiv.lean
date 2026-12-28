module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPaintProbability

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

namespace Learned

open Branching.Portions
variable {r₀ s₀ : Nat}

namespace Matrices

open Branching.Coloring (Can can_iff)
variable {data : Fin s₀ → Fin d → I} {H : Finset (Fin s₀)}

variable {J : Nat → Type} {Z : ∀ z, Nat → J z → Pair (m z)} [∀ z, Fintype (J z)]

open Phase.Learning.BatchFit.Many.Meter (pow_poly)

variable {R : Nat → Nat}

def Tested (q : Nat → Nat) (allHits : Bool) (Z : ∀ z, Nat → J z → Pair (m z)) :=
  ∀ R, PolyBound R → ∃ L, PolyBound L ∧ ∃ t, ∀ z ≥ t, ∀ k, 1 ≤ k → k ≤ q z+2 →
    Check (Z z k) (Varying.positive q z) (q z) k allHits (L z) (R z)

theorem samples_poly (pm : PolyBound m) (pq : PolyBound q)
    (pl : PolyBound L) (pr : PolyBound R) :
    PolyBound (fun z ↦ batches (m z) (q z) (L z) * R z) :=
  (((area_poly pm pq).mul pl).add (PolyBound.const 3)).mul pr

theorem of_affordable (ok : Affordable q allHits Z)
    (cards : ∀ z, 0 < Fintype.card (J z)) : Tested q allHits Z := by
  rw [affordable_iff] at ok
  intro R pr
  obtain ⟨a,n,le⟩ := (PolyBound.const 16).mul pr
  obtain ⟨L,pl,t,use⟩ := ok a
  refine ⟨L,pl,max n t,fun z hz k pos cap ↦ sufficient (cards z) ?_⟩
  obtain ⟨hn,ht⟩ := max_le_iff.mp hz
  obtain ⟨D,bill,small⟩ := use z ht k pos cap
  exact ⟨D,bill,(Nat.mul_le_mul_right _ (le z hn)).trans small⟩

theorem Tested.affordable (ok : Tested q allHits Z) (pq : PolyBound q) :
    Affordable q allHits Z := by
  rw [affordable_iff]
  intro a
  have pow : PolyBound (fun z ↦ z^a) := ⟨a,0,fun _ _ ↦ le_rfl⟩
  obtain ⟨L,pl,t,use⟩ := ok _ (((PolyBound.const 16).mul pow).mul (Batches.width_poly pq))
  exact ⟨L,pl,t,fun z hz k pos cap ↦ extract (use z hz k pos cap) le_rfl⟩

theorem tested_iff (pq : PolyBound q) (cards : ∀ z, 0 < Fintype.card (J z)) :
    Tested q allHits Z ↔ Affordable q allHits Z :=
  ⟨fun ok ↦ ok.affordable pq,fun ok ↦ of_affordable ok cards⟩

theorem comparison (pq : PolyBound q) (cards : ∀ z, 0 < Fintype.card (J z)) :
    Tested q allHits Z ↔ Learned.Tested q allHits Z :=
  (tested_iff pq cards).trans (Learned.tested_iff pq cards).symm

end Matrices

end Learned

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
