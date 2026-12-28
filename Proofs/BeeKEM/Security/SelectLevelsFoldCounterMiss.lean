module

public import Proofs.BeeKEM.Security.SelectLevelsFoldCounterCount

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
variable (pm : PolyBound m) (pq : PolyBound q) (pl : PolyBound L)
    (plan : Books m q L) (Y₀ : I → Pair (m z))

theorem missed_le [Fintype I] (pos : 1 ≤ k) (cap : k ≤ q z+2)
    (run : ∀ x, Replay.RealLog (q z) (Varying.positive q z) k (traceAt Y₀ x)) :
    (bad Y₀ (misses (menu pm pq pl plan) z k)).card ≤
      (unpaid (traceAt Y₀) (Varying.positive q z) k allHits (entries (plan z k))).card := by
  apply project
  intro x fail
  rcases fail with ⟨⟨i,hit,no⟩,free⟩|⟨obstructed,never⟩
  · refine ⟨i,unpaid_iff.mpr ⟨⟨Or.inr free,hit⟩,?_⟩⟩
    rintro ⟨f,hf,fit⟩
    obtain ⟨a,rfl⟩ := mem_entries.mp hf
    exact covered pm pq pl plan (a := a)
      ((agrees (x := (x,i)) (run x) hit).mp fit) no
  exact (never (Typical.Balance.Coverage.conflict_missed _ z k pos cap _ (run x) obstructed)).elim

theorem conflict_le [Fintype I] (D : Finset (Addr M Q → Bool))
    (run : ∀ x, Replay.RealLog Q p k (traceAt Y x)) :
    (bad Y (obstruction p Q k)).card ≤ (unpaid (traceAt Y) p k true D).card := by
  apply project
  rintro x ⟨i,hit,_,no⟩
  refine ⟨i,unpaid_iff.mpr ⟨⟨Or.inl rfl,hit⟩,?_⟩⟩
  rintro ⟨f,_,ok⟩
  exact no (Cuts.full_of_cover (run x) hit ((agrees (x := (x,i)) (run x) hit).mp ok))

def Rate (q : Nat → Nat) (Z : ∀ z, Nat → J z → Pair (m z)) (allHits : Bool) (d : Nat)
    (plan : Books m q L) :=
  ∃ t : Nat, ∀ z ≥ t, ∀ k, 1 ≤ k → k ≤ q z+2 →
    z^d * (unpaid (traceAt (Z z k)) (Varying.positive q z) k allHits (entries (plan z k))).card ≤
      Fintype.card (J z)

def Affordable (q : Nat → Nat) (allHits : Bool) (Z : ∀ z, Nat → J z → Pair (m z)) :=
  ∀ d, ∃ L, PolyBound L ∧ ∃ plan : Books m q L, Rate q Z allHits d plan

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
