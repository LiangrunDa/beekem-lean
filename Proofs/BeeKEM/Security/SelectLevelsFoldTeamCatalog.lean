module

public import Proofs.BeeKEM.Security.SelectLevelsFoldTeamAccount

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

def Catalog (p : 0 < u) (k : Nat) (i : Slot Q) (a : Transcript (User M) → Prop)
    (l : Nat) :=
  ∃ D : Finset (Addr M Q → Bool), D.card ≤ l ∧
    ∀ t, Replay.RealLog Q p k t → Screen.Accept k i.val t → a t →
      ∃ f ∈ D, Covers ((policy i f).atLog t) p k i t

theorem Catalog.weaken {a' : Transcript (User M) → Prop} (ok : Catalog p k i a l)
    (sub : ∀ t, Replay.RealLog Q p k t → Screen.Accept k i.val t → a' t → a t)
    (fee : l ≤ w) : Catalog p k i a' w := by
  obtain ⟨D,size,use⟩ := ok
  exact ⟨D,size.trans fee,fun t run hit h ↦ use t run hit (sub t run hit h)⟩

theorem combine {V W : Type} [Fintype V] {R : V → Finset W → Prop}
    (ok : ∀ v, ∃ D : Finset W, D.card ≤ l ∧ R v D) :
    ∃ B : Finset W, B.card ≤ Fintype.card V * l ∧ ∀ v, ∃ D ⊆ B, R v D := by
  classical
  choose D size use using ok
  refine ⟨univ.biUnion D,?_,fun v ↦ ⟨D v,?_,use v⟩⟩
  · simpa only [card_univ] using card_biUnion_le_card_mul univ D l (fun v _ ↦ size v)
  exact fun f h ↦ mem_biUnion.mpr ⟨v,mem_univ v,h⟩

theorem Catalog.union {V : Type} [Fintype V] {A : V → Transcript (User M) → Prop}
    (ok : ∀ v, Catalog p k i (A v) l) :
    Catalog p k i (fun t ↦ ∃ v, A v t) (Fintype.card V * l) := by
  obtain ⟨B,size,sub⟩ := combine ok
  refine ⟨B,size,?_⟩
  rintro t run hit ⟨v,h⟩
  obtain ⟨D,inc,use⟩ := sub v
  obtain ⟨f,m,cover⟩ := use t run hit h
  exact ⟨f,inc m,cover⟩

noncomputable def exceptions [Fintype I] (U : I → Transcript (User M)) (p : 0 < u)
    (k : Nat) (allHits : Bool) (good : Slot Q → Transcript (User M) → Prop) :
    Finset (I × Slot Q) := by
  classical
  exact (Twin.Rank.sample U p Q k allHits).filter fun x ↦ ¬good x.2 (U x.1)

theorem mem_exceptions [Fintype I] {x : I × Slot Q} :
    x ∈ exceptions U p k allHits good ↔
      Twin.Rank.score allHits p k x.2 (U x.1) ∧ ¬good x.2 (U x.1) := by
  classical
  rw [exceptions,mem_filter,sample_iff]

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
