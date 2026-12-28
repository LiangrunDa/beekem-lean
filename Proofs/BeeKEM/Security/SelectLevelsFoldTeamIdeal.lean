module

public import Proofs.BeeKEM.Security.SelectLevelsFoldTeamPool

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

def atIdeal (Y : I → Pair M) (p : 0 < u) (k : Nat) (allHits : Bool)
    (i : Slot Q) (t : Transcript (User M)) :=
  Twin.Rank.score allHits p k i t ∧ ∃ x, Y x false = t

variable {J : Nat → Type} {Z : ∀ z, Nat → J z → Pair (m z)}
    {W : Attention.Law m} {A₀ : PublicEvent m}

variable [∀ z, Fintype (J z)]

open Typical.Balance (conflict)
open Typical.Balance.Coverage (misses Tracks)
open Attention (mass)

open Typical.Balance.Coverage (Approximation)

def Ideal (q L : Nat → Nat) (allHits : Bool) (Z : ∀ z, Nat → J z → Pair (m z)) :=
  ∀ z k, 1 ≤ k → k ≤ q z+2 → ∀ i : Slot (q z),
    Catalog (Varying.positive q z) k i
      (atIdeal (Z z k) (Varying.positive q z) k allHits i) (L z)

theorem Ideal.regular (ok : Ideal q L allHits Z) (pl : PolyBound L)
    (more : ∀ z k i b, ∃ j, Z z k j false = Z z k i b) : Regular q allHits Z := by
  refine fun _ ↦ ⟨L,pl,0,fun z _ k pos cap ↦ ⟨_,ok z k pos cap,?_⟩⟩
  have eq : exceptions (traceAt (Z z k)) (Varying.positive q z) k allHits
      (atIdeal (Q := q z) (Z z k) (Varying.positive q z) k allHits) = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro ⟨⟨x,b⟩,i⟩ h
    obtain ⟨hit,no⟩ := mem_exceptions.mp h
    exact no ⟨hit,more z k x b⟩
  simp [eq]

def together (p : 0 < u) (k : Nat) (i : Slot Q) (a : Transcript (User M) → Prop)
    (b c : User M) :=
  ∃ t, Replay.RealLog Q p k t ∧ Screen.Accept k i.val t ∧ a t ∧
    Personal.active p i t b ∧ Personal.overdue k i t c

theorem from_graph (ok : Solves (together p k i a) l) : Catalog p k i a l := by
  classical
  obtain ⟨D,size,fit⟩ := ok
  refine ⟨D.image (fun f (a : Addr M Q) ↦ f a.1),card_image_le.trans size,?_⟩
  intro t run hit h
  let need : User M → Bool → Prop := fun b bit ↦
    if bit then Personal.active p i t b else Personal.overdue k i t b
  obtain ⟨f,m,use⟩ := fit need (fun _ _ yes no ↦ ⟨t,run,hit,h,yes,no⟩)
  exact ⟨_,mem_image_of_mem _ m,(Personal.account_iff run hit f).mpr
    ⟨fun b ↦ use b true,fun b ↦ use b false⟩⟩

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
