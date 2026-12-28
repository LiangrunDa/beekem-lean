module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPointRounds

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

namespace Positions

open TracePlan (InitialClear)
open Phase.Learning.BatchFit.Many.Meter (pow_poly)
variable {color : User M → Fin d} {ρ : Personal.Position.Names M Q}

theorem rounds_catalog (color : User M → Fin d) :
    Catalog p k i (Personal.Position.rounds color i) ((Q+3)^d) :=
  (catalog color (Personal.Position.plain M Q)).weaken
    (fun _ run hit ok ↦ Personal.Position.of_rounds run hit ok) le_rfl

variable {J : Nat → Type} {Z : ∀ z, Nat → J z → Pair (m z)} {D₀ : Nat → Nat}

def Listed (q D₀ L : Nat → Nat) (allHits : Bool) (Z : ∀ z, Nat → J z → Pair (m z)) :=
  Presented q allHits Z (fun z ↦ Fin (L z) → Scheme (m z) (q z) (D₀ z))
    (fun _ ↦ oneOf)

theorem Listed.admits (ok : Listed q D₀ L allHits Z)
    (bill : PolyBound (fun z ↦ L z * (q z+3)^(D₀ z))) : Admits q allHits Z :=
  Presented.admits ok bill (fun _ v _ _ ↦ family v)

theorem Listed.fixed (ok : Listed q (fun _ ↦ d) L allHits Z)
    (pq : PolyBound q) (pl : PolyBound L) : Admits q allHits Z :=
  ok.admits (pl.mul (pow_poly (pq.add (PolyBound.const 3)) d))

def Rounds (q : Nat → Nat) (d : Nat) (Z : ∀ z, Nat → J z → Pair (m z)) :=
  ∀ z k, 1 ≤ k → k ≤ q z+2 → ∀ i : Slot (q z), ∃ color : User (m z) → Fin d, ∀ x,
    Screen.Accept k i.val (Z z k x false) → Personal.Position.rounds color i (Z z k x false)

theorem Rounds.admits (ok : Rounds q d Z) (pq : PolyBound q) : Admits q true Z := by
  refine ⟨_,pow_poly (pq.add (PolyBound.const 3)) d,fun z k pos cap i ↦ ?_⟩
  obtain ⟨tag,step⟩ := ok z k pos cap i
  refine (rounds_catalog tag).weaken ?_ le_rfl
  rintro _ _ hit ⟨_,x,rfl⟩
  exact step x hit

def Intact (q : Nat → Nat) (d : Nat) (Z : ∀ z, Nat → J z → Pair (m z)) :=
  Presented q true Z (fun z ↦ User (m z) → Fin d) (fun _ ↦ simple)

theorem Intact.admits (ok : Intact q d Z) (pq : PolyBound q) : Admits q true Z :=
  Presented.admits ok (pow_poly (pq.add (PolyBound.const 3)) d)
    (fun _ tag _ _ ↦ simple_catalog tag)

end Positions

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
