module

public import Proofs.BeeKEM.Security.SelectLevelsFoldTeamOrder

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

variable {J : Nat → Type} {Z : ∀ z, Nat → J z → Pair (m z)}
    {W : Attention.Law m} {A₀ : PublicEvent m}

open Typical.Balance (conflict)
open Typical.Balance.Coverage (misses Tracks)
open Attention (mass)

open Typical.Balance.Coverage (Approximation)

open Phase.Learning.BatchFit.Many.Meter (pow_poly)

def Admits (q : Nat → Nat) (allHits : Bool) (Z : ∀ z, Nat → J z → Pair (m z)) :=
  ∃ L, PolyBound L ∧ Ideal q L allHits Z

def Presented (q : Nat → Nat) (allHits : Bool) (Z : ∀ z, Nat → J z → Pair (m z))
    (V : Nat → Type)
    (test : ∀ z, V z → Nat → Slot (q z) → Transcript (User (m z)) → Prop) :=
  ∀ z k, 1 ≤ k → k ≤ q z+2 → ∀ i, ∃ v : V z, ∀ x,
    Twin.Rank.score allHits (Varying.positive q z) k i (Z z k x false) →
      test z v k i (Z z k x false)

theorem Presented.admits {V : Nat → Type}
    {test : ∀ z, V z → Nat → Slot (q z) → Transcript (User (m z)) → Prop}
    (ok : Presented q allHits Z V test) (pl : PolyBound L)
    (use : ∀ z v k i, Catalog (Varying.positive q z) k i (test z v k i) (L z)) :
    Admits q allHits Z := by
  refine ⟨L,pl,fun z k pos cap i ↦ ?_⟩
  obtain ⟨v,valid⟩ := ok z k pos cap i
  refine (use z v k i).weaken ?_ le_rfl
  rintro t _ _ ⟨hit,x,rfl⟩
  exact valid x hit

def Boxed (q : Nat → Nat) (d : Nat) (allHits : Bool)
    (Z : ∀ z, Nat → J z → Pair (m z)) :=
  Presented q allHits Z (fun z ↦ Fin d → User (m z) → Nat) (fun _ ↦ inside)

theorem Boxed.admits (ok : Boxed q d allHits Z) (pm : PolyBound m) :
    Admits q allHits Z :=
  Presented.admits ok (pow_poly (pm.add (PolyBound.const 2)) d)
    (fun _ axis _ _ ↦ box_catalog axis)

def Colored (q L : Nat → Nat) (allHits : Bool) (Z : ∀ z, Nat → J z → Pair (m z)) :=
  Presented q allHits Z (fun z ↦ User (m z) → Fin (L z)) (fun _ ↦ colors)

theorem Colored.admits (ok : Colored q L allHits Z) (pl : PolyBound (fun z ↦ 2^(L z))) :
    Admits q allHits Z :=
  Presented.admits ok pl (fun _ tag _ _ ↦ color_catalog tag)

theorem Admits.affordable [∀ z, Fintype (J z)] (ok : Admits q allHits Z) (pq : PolyBound q)
    (run : Realized q Z) (more : ∀ z k i b, ∃ j, Z z k j false = Z z k i b) :
    Affordable q allHits Z := by
  obtain ⟨L,pl,ideal⟩ := ok
  exact (ideal.regular pl more).affordable pq (PairCount.real run more)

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
