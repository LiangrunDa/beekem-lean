module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPortionSize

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

def accepts (U : I → Transcript (User M)) (p : 0 < u) (k : Nat)
    (x : I × Slot Q) (f : Addr M Q → Bool) :=
  fits (asks U p k) f x

noncomputable def label (U : I → Transcript (User M)) (p : 0 < u) (Q k : Nat)
    (allHits : Bool) :=
  Portions.labels (accepts U p k) (Twin.Rank.sample U p Q k allHits)

noncomputable def residual (U : I → Transcript (User M)) (p : 0 < u) (Q k : Nat)
    (allHits : Bool) (e : Nat) :=
  Portions.tail (label U p Q k allHits) (Twin.Rank.sample U p Q k allHits) e

theorem valid (U : I → Transcript (User M)) (p : 0 < u) (Q k : Nat) (allHits : Bool) :
    Portions.Good (accepts U p k) (Twin.Rank.sample U p Q k allHits)
      (label U p Q k allHits) :=
  Portions.good _ _

theorem agrees_on (same : ∀ a b, request p k x.2 (U x.1) a b ↔ request p k y.2 (U y.1) a b) :
    label U p Q k allHits x = label U p Q k allHits y := by
  apply (valid _ _ _ _ _).same
  intro f
  simp only [accepts,fits,asks,same]

theorem by_log (slot : x.2 = y.2) (eq : U x.1 = U y.1) :
    label U p Q k allHits x = label U p Q k allHits y :=
  agrees_on fun _ _ ↦ by rw [slot,eq]

theorem covered (run : Replay.RealLog Q p k (U x.1))
    (h : Twin.Rank.score allHits p k x.2 (U x.1))
    (eq : label U p Q k allHits x = some f) :
    Covers ((policy x.2 f).atLog (U x.1)) p k x.2 (U x.1) :=
  (agrees run h.2).mp ((valid _ _ _ _ _).sound _ (sample_iff.mpr h) _ eq)

theorem zero (run : ∀ j, Replay.RealLog Q p k (U j)) :
    residual U p Q k allHits 0 = Patterns.failures U p Q k allHits := by
  ext x
  rw [residual,Portions.tail_zero,sample_iff,Patterns.failure_iff]
  refine and_congr_right fun h ↦ ?_
  rw [(valid U p Q k allHits).none (sample_iff.mpr h)]
  apply not_congr
  refine ⟨?_,fun full ↦ ⟨_,(Patterns.fits_iff (f := fun _ ↦ false)
    (run x.1) h.2).mpr full⟩⟩
  rintro ⟨f,fit⟩
  exact Cuts.full_of_cover (run x.1) h.2 ((agrees (run x.1) h.2).mp fit)

theorem missed (D : Finset (Addr M Q → Bool)) :
    Portions.missed (accepts U p k) (Twin.Rank.sample U p Q k allHits) D =
      unpaid U p k allHits D := by
  ext x
  rw [Portions.mem_missed,sample_iff,unpaid_iff]
  rfl

theorem sample_size :
    (Twin.Rank.sample (traceAt Y) p Q k allHits).card ≤ 2*(Q+1)*Fintype.card I := by
  refine (card_le_card (subset_univ _)).trans_eq ?_
  rw [card_univ,Fintype.card_prod,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
  ac_rfl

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
