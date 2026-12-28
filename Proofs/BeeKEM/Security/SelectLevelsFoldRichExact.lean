module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRichBounds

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

namespace Patterns

open Branching
open Phase.Learning.BatchFit.Prune.Filtered
variable {f : Addr M Q → Bool} {x : I × Slot Q}

noncomputable def code (U : I → Transcript (User M)) (p : 0 < u) (k : Nat)
    (f : Addr M Q → Bool) : I × Slot Q → Finset (Addr M Q) :=
  Frequent.fill (asks U p k) f

theorem fits_iff (run : Replay.RealLog Q p k (U x.1))
    (hit : Screen.Accept k x.2.val (U x.1)) :
    fits (asks U p k) (Frequent.bit (code U p k f x)) x ↔ Cuts.Full p k x.2 (U x.1) := by
  constructor
  · exact fun h ↦ Cuts.full_of_cover run hit ((agrees run hit).mp h)
  intro full
  have safe := (Turns.outside_iff run.log).mp ((TracePlan.full_iff p).mp full).2
  apply Frequent.fits_fill.mpr
  intro v yes no
  exact disjoint_left.mp (safe v.1) yes (mem_inter.mp no).1

variable [Fintype I]

noncomputable def failures (U : I → Transcript (User M)) (p : 0 < u)
    (Q k : Nat) (allHits : Bool) : Finset (I × Slot Q) := by
  classical
  exact (Twin.Rank.sample U p Q k allHits).filter fun x ↦ ¬ Cuts.Full p k x.2 (U x.1)

theorem failure_iff :
    x ∈ failures U p Q k allHits ↔
      Twin.Rank.score allHits p k x.2 (U x.1) ∧ ¬ Cuts.Full p k x.2 (U x.1) := by
  classical
  rw [failures,mem_filter,sample_iff]

theorem errors_eq (run : ∀ j, Replay.RealLog Q p k (U j)) :
    Frequent.errors (asks U p k) (Twin.Rank.sample U p Q k allHits) (code U p k f) =
      failures U p Q k allHits := by
  ext x
  rw [Frequent.mem_errors,sample_iff,failure_iff]
  exact and_congr_right fun h ↦ not_congr (fits_iff (run x.1) h.2)

theorem no_failures (run : ∀ j, Replay.RealLog Q p k (U j)) :
    failures U p Q k false = ∅ := by
  apply eq_empty_of_forall_notMem
  intro x m
  obtain ⟨⟨ok,hit⟩,no⟩ := failure_iff.mp m
  exact ok.resolve_left (by decide) ⟨x.2,hit,Native.present_of_hit (run x.1) hit,no⟩

theorem failure_sub (run : ∀ j, Replay.RealLog Q p k (U j))
    (D : Finset (Addr M Q → Bool)) :
    failures U p Q k allHits ⊆ unpaid U p k allHits D := by
  intro x m
  obtain ⟨h,off⟩ := failure_iff.mp m
  refine unpaid_iff.mpr ⟨h,?_⟩
  rintro ⟨_,_,fit⟩
  exact off (Cuts.full_of_cover (run x.1) h.2 ((agrees (run x.1) h.2).mp fit))

end Patterns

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
