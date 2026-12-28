module

public import Proofs.BeeKEM.Security.SelectLevelsFoldTeamCatalog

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

namespace Groups

open RunBook.Restriction
open Branching.Removal (Solves)
open TracePlan (LocalPeers members people)
variable {good : Slot Q → Transcript (User M) → Prop}

theorem pool [Fintype I] (run : ∀ x, Replay.RealLog Q p k (U x))
    (each : ∀ i, Catalog p k i (good i) l) :
    ∃ D : Finset (Addr M Q → Bool), D.card ≤ (Q+1) * l ∧
      unpaid U p k allHits D ⊆ exceptions U p k allHits good := by
  obtain ⟨B,size,use⟩ := combine each
  refine ⟨B,?_,?_⟩
  · simpa only [Slot,Fintype.card_fin] using size
  rintro ⟨x,i⟩ h
  obtain ⟨hit,no⟩ := unpaid_iff.mp h
  refine mem_exceptions.mpr ⟨hit,fun accept ↦ ?_⟩
  obtain ⟨D,inc,ok⟩ := use i
  obtain ⟨f,m,covers⟩ := ok _ (run x) hit.2 accept
  exact no ⟨f,inc m,(agrees (x := (x,i)) (run x) hit.2).mpr covers⟩

variable {J : Nat → Type} {Z : ∀ z, Nat → J z → Pair (m z)}
    {W : Attention.Law m} {A₀ : PublicEvent m}

variable [∀ z, Fintype (J z)]

open Typical.Balance (conflict)
open Typical.Balance.Coverage (misses Tracks)
open Attention (mass)

open Typical.Balance.Coverage (Approximation)

def Regular (q : Nat → Nat) (allHits : Bool) (Z : ∀ z, Nat → J z → Pair (m z)) :=
  ∀ d : Nat, ∃ L, PolyBound L ∧ ∃ t, ∀ z ≥ t, ∀ k, 1 ≤ k → k ≤ q z+2 →
    ∃ good : Slot (q z) → Transcript (User (m z)) → Prop,
      (∀ i, Catalog (Varying.positive q z) k i (good i) (L z)) ∧
      z^d * (exceptions (traceAt (Z z k)) (Varying.positive q z) k allHits good).card ≤
        Fintype.card (J z)

theorem Regular.affordable (ok : Regular q allHits Z) (pq : PolyBound q)
    (run : PairCount.BothReal q Z) : Affordable q allHits Z := by
  rw [affordable_iff]
  intro d
  obtain ⟨L,pl,t,use⟩ := ok d
  refine ⟨_,(pq.add (PolyBound.const 1)).mul pl,t,fun z hz k pos cap ↦ ?_⟩
  obtain ⟨_,each,low⟩ := use z hz k pos cap
  obtain ⟨D,size,sub⟩ := pool (allHits := allHits) (run z k) each
  exact ⟨D,size,(Nat.mul_le_mul_left _ (card_le_card sub)).trans low⟩

theorem regular_of_affordable (ok : Affordable q allHits Z) : Regular q allHits Z := by
  rw [affordable_iff] at ok
  intro d
  obtain ⟨L,pl,t,use⟩ := ok d
  refine ⟨L,pl,t,fun z hz k pos cap ↦ ?_⟩
  obtain ⟨D,size,low⟩ := use z hz k pos cap
  let good := fun (i : Slot (q z)) (t : Transcript (User (m z))) ↦
    ∃ f ∈ D, ∀ a b, request (Varying.positive q z) k i t a b → f a = b
  refine ⟨good,fun i ↦ ⟨D,size,?_⟩,le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) low⟩
  · rintro t run hit ⟨f,m,yes⟩
    exact ⟨f,m,(fit_iff run hit).mpr yes⟩
  exact fun _ h ↦ unpaid_iff.mpr (mem_exceptions.mp h)

end Groups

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
