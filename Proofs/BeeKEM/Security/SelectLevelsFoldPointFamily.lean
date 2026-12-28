module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPointSync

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

def accepts (color : User M → Fin d) (ρ : Personal.Position.Names M Q) (k : Nat) (i : Slot Q)
    (t : Transcript (User M)) :=
  LocalPeers i t ∧ InitialClear k i t ∧ Personal.Position.sync color ρ i t ∧ Personal.Position.spare color ρ k i t

def simple (color : User M → Fin d) (k : Nat) (i : Slot Q) (t : Transcript (User M)) :=
  LocalPeers i t ∧ InitialClear k i t ∧ Personal.Position.closed color i t ∧ Personal.Position.uniform color i t

theorem of_simple (run : Replay.RealLog Q p k t) (hit : Screen.Accept k i.val t)
    (ok : simple color k i t) :
    accepts color (Personal.Position.plain M Q) k i t := by
  obtain ⟨vis,clear,all,same⟩ := ok
  exact ⟨vis,clear,(Personal.Position.plain_iff run hit color).mpr same,
    Personal.Position.closed_spare all _⟩

def pattern (color : User M → Fin d) (ρ : Personal.Position.Names M Q) (v : Fin d → Personal.Position.Code Q) :=
  Personal.Position.read (Personal.Position.table color ρ v)

theorem catalog (color : User M → Fin d) (ρ : Personal.Position.Names M Q) :
    Catalog p k i (accepts color ρ k i) ((Q+3)^d) := by
  classical
  refine ⟨univ.image (pattern color ρ),card_image_le.trans_eq ?_,?_⟩
  · rw [card_univ,Fintype.card_fun]
    unfold Personal.Position.Code
    rw [Fintype.card_option,Fintype.card_fin,Fintype.card_fin]
  rintro t run hit ⟨vis,rest⟩
  obtain ⟨v,ok⟩ := (Personal.Position.table_iff run hit vis color ρ).mpr rest
  exact ⟨_,mem_image_of_mem _ (mem_univ v),ok⟩

theorem simple_catalog (color : User M → Fin d) :
    Catalog p k i (simple color k i) ((Q+3)^d) :=
  (catalog color (Personal.Position.plain M Q)).weaken (fun _ run hit ok ↦ of_simple run hit ok) le_rfl

abbrev Scheme (M Q d : Nat) := (User M → Fin d) × Personal.Position.Names M Q

def oneOf (schemes : Fin w → Scheme M Q d) (k : Nat) (i : Slot Q)
    (t : Transcript (User M)) :=
  ∃ a, accepts (schemes a).1 (schemes a).2 k i t

theorem family (schemes : Fin w → Scheme M Q d) :
    Catalog p k i (oneOf schemes k i) (w*(Q+3)^d) := by
  have step :=
    (Catalog.union (p := p) (i := i) (k := k)
      (A := fun a ↦ accepts (schemes a).1 (schemes a).2 k i)
      (fun a ↦ catalog (schemes a).1 (schemes a).2))
  rw [Fintype.card_fin] at step
  exact step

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
