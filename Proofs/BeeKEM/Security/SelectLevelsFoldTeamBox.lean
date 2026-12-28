module

public import Proofs.BeeKEM.Security.SelectLevelsFoldTeamWatch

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

variable {V : Type}

def hull (axis : Fin d → V → Nat) (A : V → Prop) (c : V) :=
  ∀ j, ∃ b, A b ∧ axis j c ≤ axis j b

def bounded (axis : Fin d → V → Nat) (v : Fin d → Option V) (c : V) :=
  ∀ j, ∃ b, v j = some b ∧ axis j c ≤ axis j b

theorem extreme [Fintype V] (r : V → Nat) (A : V → Prop) :
    ∃ v : Option V, ∀ c,
      (∃ b, v = some b ∧ r c ≤ r b) ↔ ∃ b, A b ∧ r c ≤ r b := by
  classical
  let S := univ.filter A
  by_cases non : S.Nonempty
  · obtain ⟨b,m,top⟩ := exists_max_image S r non
    refine ⟨some b,fun c ↦ ⟨?_,?_⟩⟩
    · rintro ⟨a,e,le⟩
      cases e
      exact ⟨b,(mem_filter.mp m).2,le⟩
    rintro ⟨a,h,le⟩
    exact ⟨b,rfl,le.trans (top a (mem_filter.mpr ⟨mem_univ _,h⟩))⟩
  refine ⟨none,fun c ↦ ⟨?_,?_⟩⟩
  · rintro ⟨a,h,_⟩
    contradiction
  rintro ⟨a,h,_⟩
  exact (non ⟨a,mem_filter.mpr ⟨mem_univ _,h⟩⟩).elim

theorem extremes [Fintype V] (axis : Fin d → V → Nat) (A : V → Prop) :
    ∃ v, ∀ c, bounded axis v c ↔ hull axis A c := by
  choose v ok using fun j ↦ extreme (axis j) A
  exact ⟨v,fun c ↦ forall_congr' fun j ↦ ok j c⟩

theorem hull_tables [Fintype V] (axis : Fin d → V → Nat) :
    ∃ D : Finset (V → Bool), D.card ≤ (Fintype.card V + 1)^d ∧
      ∀ A : V → Prop, ∃ f ∈ D, ∀ c, f c = true ↔ hull axis A c := by
  classical
  let bit := fun v c ↦ decide (bounded axis v c)
  refine ⟨univ.image bit,card_image_le.trans_eq ?_,?_⟩
  · rw [card_univ,Fintype.card_fun,Fintype.card_option,Fintype.card_fin]
  intro A
  obtain ⟨v,iff⟩ := extremes axis A
  exact ⟨bit v,mem_image_of_mem _ (mem_univ v),fun c ↦ decide_eq_true_iff.trans (iff c)⟩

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
