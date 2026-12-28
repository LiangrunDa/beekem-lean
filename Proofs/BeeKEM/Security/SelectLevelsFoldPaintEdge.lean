module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPaintTable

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

namespace Learned

open Branching.Portions
variable {r₀ s₀ : Nat}

namespace Matrices

open Branching.Coloring (Can can_iff)
variable {data : Fin s₀ → Fin d → I} {H : Finset (Fin s₀)}

open RunBook.Restriction (through blocked)
open Turns (want atSlot)
open Scan (lastAdd later issuedAfter)

variable {j : Slot Q} {t' : Transcript (User M)} {v w : Node s₀ d Q}

def intersects (p : 0 < u) (k : Nat) (i j : Slot Q) (t t' : Transcript (User M)) :=
  ∃ b s, Query.compromise b s ∈ t'.log ∧
    ((0 ∈ want p i t b ∧ later t'.log s b (lastAdd t'.log s b) < k) ∨
      ∃ r ≤ j, Query.update b (r.val+1) ∈ t'.log ∧ atSlot t' r b ∈ want p i t b ∧
        r.val+1 ∈ s ∧ issuedAfter t'.log s b (r.val+1) < k)

theorem request_iff (run : Replay.RealLog Q p k t') :
    (∃ a, request p k i t a true ∧ request p k j t' a false) ↔
      intersects p k i j t t' := by
  constructor
  · rintro ⟨⟨b,r⟩,on,off⟩
    change r.val ∈ want p i t b at on
    change r.val ∈ blocked (through M j) k t' b at off
    obtain ⟨ban,used⟩ := mem_inter.mp off
    obtain ⟨s,leak,seg⟩ := Turns.mem_bans.mp ban
    refine ⟨b,s,leak,?_⟩
    rcases Turns.mem_demand.mp used with ⟨_,eq⟩ | ⟨a,le,up,eq⟩
    · rw [eq] at on seg
      exact .inl ⟨on,Turns.initial_iff.mpr (Turns.zero_segment.mp seg)⟩
    rw [eq] at on seg
    exact .inr ⟨a,of_decide_eq_true le,up,on,(Turns.at_segment run.log leak up).mp seg⟩
  rintro ⟨b,s,leak,⟨on,lt⟩ | ⟨r,le,up,on,seen,lt⟩⟩
  · refine ⟨(b,0),on,?_⟩
    exact mem_inter.mpr ⟨Turns.mem_bans.mpr
      ⟨s,leak,Turns.zero_segment.mpr (Turns.initial_iff.mp lt)⟩,
      Turns.mem_demand.mpr (.inl ⟨rfl,rfl⟩)⟩
  have bound := Adaptive.Ordinal.issued_le run up
  refine ⟨(b,⟨_,Nat.lt_succ_of_le bound⟩),on,?_⟩
  exact mem_inter.mpr ⟨Turns.mem_bans.mpr
    ⟨s,leak,(Turns.at_segment run.log leak up).mpr ⟨seen,lt⟩⟩,
    Turns.mem_demand.mpr (.inr ⟨r,decide_eq_true le,up,rfl⟩)⟩

theorem edge_iff (run : Replay.RealLog Q p k (trace Y data w)) :
    Coloring.edge (requirement Y p k data) v w ↔
      intersects p k v.2.2.2 w.2.2.2 (trace Y data v) (trace Y data w) :=
  request_iff run

theorem loop_iff (run : Replay.RealLog Q p k (trace Y data v))
    (hit : Screen.Accept k v.2.2.2.val (trace Y data v)) :
    Coloring.edge (requirement Y p k data) v v ↔
      ¬Cuts.Full p k v.2.2.2 (trace Y data v) := by
  let x : Unit × Slot Q := ((),v.2.2.2)
  let U : Unit → Transcript (User M) := fun _ ↦ trace Y data v
  have h := Patterns.fits_iff (U := U) (x := x) (f := fun _ ↦ false) run hit
  rw [Patterns.code,Frequent.fits_fill] at h
  rw [← h]
  simp only [not_forall,not_not,exists_prop]
  rfl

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
