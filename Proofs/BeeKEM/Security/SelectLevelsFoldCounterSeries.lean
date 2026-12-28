module

public import Proofs.BeeKEM.Security.SelectLevelsFoldCounterGraph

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

open Branching.Removal (Solves Ranked)
open Phase.Learning.BatchFit.Many.Meter (pow_poly)

theorem area_poly (pm : PolyBound m) (pq : PolyBound q) :
    PolyBound (fun z ↦ area (m z) (q z)) :=
  (pm.add (PolyBound.const 1)).mul (pq.add (PolyBound.const 2))

def Graphs (q : Nat → Nat) (allHits : Bool) (Z : ∀ z, Nat → J z → Pair (m z)) :=
  ∀ a : Nat, ∃ L, PolyBound L ∧ ∃ t : Nat, ∀ z ≥ t, ∀ k, 1 ≤ k → k ≤ q z+2 →
    ∃ e, z^a * e ≤ Fintype.card (J z) ∧
      Solves (links (traceAt (Z z k)) (Varying.positive q z) (q z) k allHits e) (L z)

def IdealGraph (q L : Nat → Nat) (allHits : Bool) (Z : ∀ z, Nat → J z → Pair (m z)) :=
  ∀ z k, 1 ≤ k → k ≤ q z+2 →
    Solves (links (fun j ↦ Z z k j false) (Varying.positive q z) (q z) k allHits 0) (L z)

theorem IdealGraph.graphs (ok : IdealGraph q L allHits Z) (pl : PolyBound L)
    (more : ∀ z k i b, ∃ j, Z z k j false = Z z k i b) : Graphs q allHits Z := by
  refine fun _ ↦ ⟨L,pl,0,fun z _ k pos cap ↦ ⟨0,by simp,?_⟩⟩
  rw [both (more z k)]
  exact ok z k pos cap

theorem Graphs.affordable (ok : Graphs q allHits Z) (pm : PolyBound m) (pq : PolyBound q) :
    Affordable q allHits Z := by
  rw [affordable_iff]
  obtain ⟨b,n,fee⟩ := pow_poly (area_poly pm pq) 2
  intro a
  obtain ⟨L,pl,t,le⟩ := ok (a+b)
  refine ⟨L,pl,max n t,fun z hz k pos cap ↦ ?_⟩
  obtain ⟨hn,ht⟩ := max_le_iff.mp hz
  obtain ⟨e,small,feasible⟩ := le z ht k pos cap
  obtain ⟨D,cheap,few⟩ := graph_bound feasible
  rw [pow_add,mul_assoc] at small
  exact ⟨D,cheap,(Nat.mul_le_mul_left _
    (few.trans (Nat.mul_le_mul_right e (fee z hn)))).trans small⟩

def NoTree (q : Nat → Nat) (allHits : Bool) (Z : ∀ z, Nat → J z → Pair (m z)) (d : Nat) :=
  ∀ a : Nat, ∃ t : Nat, ∀ z ≥ t, ∀ k, 1 ≤ k → k ≤ q z+2 →
    ∃ e, z^a * e ≤ Fintype.card (J z) ∧
      ¬ Branching.tree (asks (traceAt (Z z k)) (Varying.positive q z) k) e d
        (Twin.Rank.sample (traceAt (Z z k)) (Varying.positive q z) (q z) k allHits)

theorem NoTree.affordable (ok : NoTree q allHits Z d) (pm : PolyBound m) (pq : PolyBound q) :
    Affordable q allHits Z := by
  rw [affordable_iff]
  obtain ⟨b,n,fee⟩ := pow_poly (area_poly pm pq) d
  intro a
  obtain ⟨t,le⟩ := ok (a+b)
  refine ⟨_,Branching.width_poly (area_poly pm pq) d,max n t,fun z hz k pos cap ↦ ?_⟩
  obtain ⟨hn,ht⟩ := max_le_iff.mp hz
  obtain ⟨e,small,no⟩ := le z ht k pos cap
  obtain ⟨D,cheap,few⟩ := tree_bound no
  rw [pow_add,mul_assoc] at small
  exact ⟨D,cheap,(Nat.mul_le_mul_left _
    (few.trans (Nat.mul_le_mul_right e (fee z hn)))).trans small⟩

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
