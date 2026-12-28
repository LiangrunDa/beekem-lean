module

public import Proofs.BeeKEM.Security.SelectLevelsFoldCounterAsk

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

abbrev Books (m q L : Nat → Nat) :=
  ∀ z, Nat → Fin (L z) → Addr (m z) (q z) → Bool

noncomputable def menu (pm : PolyBound m) (pq : PolyBound q) (pl : PolyBound L)
    (plan : Books m q L) : Policies.Rules m q where
  size z := (q z+1)*L z
  poly := (pq.add (PolyBound.const 1)).mul pl
  entry z k a :=
    let v : Slot (q z) × Fin (L z) := finProdFinEquiv.symm a
    policy v.1 (plan z k v.2)
  read z k a :=
    let v : Slot (q z) × Fin (L z) := finProdFinEquiv.symm a
    RunBook.Restriction.Personal.read v.1 (plan z k v.2)
  fee := ⟨_,RunBook.Restriction.Personal.bill_poly pm pq,fun z k _ a ↦
    let v : Slot (q z) × Fin (L z) := finProdFinEquiv.symm a
    RunBook.Restriction.Personal.bound v.1 (plan z k v.2)⟩

theorem lookup (pm : PolyBound m) (pq : PolyBound q) (pl : PolyBound L)
    (plan : Books m q L) (i : Slot (q z)) (a : Fin (L z)) :
    ∃ v, (menu pm pq pl plan).entry z k v = policy i (plan z k a) := by
  refine ⟨finProdFinEquiv (i,a),?_⟩
  simp only [menu,Equiv.symm_apply_apply]

theorem covered (pm : PolyBound m) (pq : PolyBound q) (pl : PolyBound L)
    (plan : Books m q L) {i : Slot (q z)} {t : Transcript (User (m z))}
    {a : Fin (L z)} (hit : Covers ((policy i (plan z k a)).atLog t) (Varying.positive q z) k i t) :
    ¬ ByRequest.uncovered (menu pm pq pl plan) z k i t := by
  intro miss
  obtain ⟨r,_,_,no⟩ := (ByRequest.uncovered_iff _ i t).mp miss
  obtain ⟨v,eq⟩ := lookup (k := k) pm pq pl plan i a
  exact no ⟨v,by rw [eq,← preserved (Survives.Position.follows r.val t)]; exact hit⟩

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
