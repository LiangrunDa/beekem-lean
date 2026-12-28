module

public import Proofs.BeeKEM.Security.SelectLevelsFoldCounterRead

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

def asks (U : I → Transcript (User M)) (p : 0 < u) (k : Nat)
    (v : Addr M Q) (b : Bool) (x : I × Slot Q) :=
  request p k x.2 (U x.1) v b

theorem agrees {f : Addr M Q → Bool} {x : I × Slot Q}
    (run : Replay.RealLog Q p k (U x.1)) (hit : Screen.Accept k x.2.val (U x.1)) :
    fits (asks U p k) f x ↔ Covers ((policy x.2 f).atLog (U x.1)) p k x.2 (U x.1) :=
  (fit_iff run hit).symm

noncomputable def entries (B₁ : Fin l → Addr M Q → Bool) : Finset (Addr M Q → Bool) := by
  classical
  exact univ.image B₁

theorem mem_entries {f : Addr M Q → Bool} :
    f ∈ entries B₁ ↔ ∃ j, B₁ j = f := by
  classical
  simp [entries]

noncomputable def unpaid [Fintype I] (U : I → Transcript (User M)) (p : 0 < u)
    (k : Nat) (allHits : Bool) (D₁ : Finset (Addr M Q → Bool)) :=
  Branching.missed (asks U p k) (Twin.Rank.sample U p Q k allHits) D₁

theorem unpaid_iff [Fintype I] {x : I × Slot Q} :
    x ∈ unpaid U p k allHits D₁ ↔
      Twin.Rank.score allHits p k x.2 (U x.1) ∧ ¬ ∃ f ∈ D₁, fits (asks U p k) f x := by
  rw [unpaid,Branching.mem_missed,sample_iff]

theorem pad [Fintype I] (le : D₁.card ≤ l) :
    ∃ B₁ : Fin l → Addr M Q → Bool,
      unpaid U p k allHits (entries B₁) ⊆ unpaid U p k allHits D₁ := by
  obtain ⟨B,surj⟩ := PartialCover.enumerate D₁ le
  refine ⟨B,fun x hx ↦ ?_⟩
  obtain ⟨mem,no⟩ := unpaid_iff.mp hx
  refine unpaid_iff.mpr ⟨mem,?_⟩
  rintro ⟨f,hf,ok⟩
  exact no ⟨_,mem_entries.mpr (surj f hf),ok⟩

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
