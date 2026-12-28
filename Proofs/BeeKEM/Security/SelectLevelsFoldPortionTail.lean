module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPortionCode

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

variable {J : Nat → Type} {Z : ∀ z, Nat → J z → Pair (m z)} [∀ z, Fintype (J z)]

open Phase.Learning.BatchFit.Many.Meter (pow_poly)

def Light (q : Nat → Nat) (allHits : Bool) (Z : ∀ z, Nat → J z → Pair (m z)) :=
  ∀ a : Nat, ∃ b t : Nat, ∀ z ≥ t, ∀ k, 1 ≤ k → k ≤ q z+2 →
    z^a * (residual (traceAt (Z z k)) (Varying.positive q z) (q z) k allHits
      (Fintype.card (J z) / z^b)).card ≤ Fintype.card (J z)

def Compact (q : Nat → Nat) (allHits : Bool) (Z : ∀ z, Nat → J z → Pair (m z)) :=
  ∀ a : Nat, ∃ b t : Nat, ∀ z ≥ t, ∀ k, 1 ≤ k → k ≤ q z+2 →
    let U := traceAt (Z z k)
    let p := Varying.positive q z
    ∀ B ⊆ Twin.Rank.sample U p (q z) k allHits,
      Portions.Sparse (accepts U p k) B (Fintype.card (J z) / z^b) →
        z^a * B.card ≤ Fintype.card (J z)

theorem Compact.light (ok : Compact q allHits Z) : Light q allHits Z := by
  intro a
  obtain ⟨b,t,use⟩ := ok a
  refine ⟨b,t,fun z hz k pos cap ↦ use z hz k pos cap _ ?_ ?_⟩
  · exact fun _ mem ↦ (Portions.mem_tail.mp mem).1
  exact (valid _ _ _ _ _).small _

theorem compact_of_affordable (ok : Affordable q allHits Z) :
    Compact q allHits Z := by
  rw [affordable_iff] at ok
  intro a
  obtain ⟨L,⟨b,n,bound⟩,t,use⟩ := ok (a+1)
  refine ⟨a+1+b,max 2 (max n t),fun z hz k pos cap B sub low ↦ ?_⟩
  obtain ⟨large,rest⟩ := max_le_iff.mp hz
  obtain ⟨hn,ht⟩ := max_le_iff.mp rest
  obtain ⟨D,le,few⟩ := use z ht k pos cap
  refine low.accuracy sub large (le.trans (bound z hn)) ?_
  rwa [missed]

theorem Light.affordable (ok : Light q allHits Z) (pq : PolyBound q) :
    Affordable q allHits Z := by
  rw [affordable_iff]
  intro a
  obtain ⟨b,t,use⟩ := ok a
  have poly : PolyBound (fun z ↦ z^b) := ⟨b,0,fun _ _ ↦ le_rfl⟩
  refine ⟨_,((PolyBound.const 2).mul (pq.add (PolyBound.const 1))).mul poly,max 1 t,
    fun z hz k pos cap ↦ ?_⟩
  obtain ⟨large,ht⟩ := max_le_iff.mp hz
  obtain ⟨D,size,le⟩ :=
    (valid (traceAt (Z z k)) (Varying.positive q z) (q z) k allHits).use_tail
      (b := b) large sample_size (use z ht k pos cap)
  rw [missed] at le
  exact ⟨D,size,le⟩

theorem light_iff (pq : PolyBound q) : Light q allHits Z ↔ Affordable q allHits Z :=
  ⟨fun ok ↦ ok.affordable pq,fun ok ↦ (compact_of_affordable ok).light⟩

theorem compact_iff (pq : PolyBound q) : Compact q allHits Z ↔ Light q allHits Z :=
  ⟨Compact.light,fun ok ↦ compact_of_affordable (ok.affordable pq)⟩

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
