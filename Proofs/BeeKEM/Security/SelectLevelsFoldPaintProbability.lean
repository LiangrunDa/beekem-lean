module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPaintEdge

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

namespace Learned

open Branching.Portions
variable {r₀ s₀ : Nat}

namespace Matrices

open Branching.Coloring (Can can_iff)
variable {data : Fin s₀ → Fin d → I} {H : Finset (Fin s₀)}

noncomputable def accepted (Y : I → Pair M) (p : 0 < u) (Q k : Nat)
    (allHits : Bool) (l s d : Nat) : Finset (Fin s → Fin d → I) := by
  classical
  exact univ.filter (keeps Y p Q k allHits l)

theorem mem_accepted :
    data ∈ accepted Y p Q k allHits l s₀ d ↔ keeps Y p Q k allHits l data := by
  classical
  simp only [accepted,mem_filter,mem_univ,true_and]

theorem accepted_eq :
    accepted Y p Q k allHits l s₀ d =
      Empirical.trainable (Empirical.blocks (pool Y p Q k allHits l) d) s₀ := by
  ext data
  rw [mem_accepted,keeps_iff]

def Check (Y : I → Pair M) (p : 0 < u) (Q k : Nat) (allHits : Bool) (l d : Nat) :=
  Fintype.card (Fin (batches M Q l) → Fin d → I) <
    2 * (accepted Y p Q k allHits l (batches M Q l) d).card

theorem check_iff :
    Check Y p Q k allHits l d ↔
      Empirical.Often (Empirical.blocks (pool Y p Q k allHits l) d) (batches M Q l) := by
  rw [Check,accepted_eq,Empirical.Often]

theorem sufficient (pos : 0 < Fintype.card I)
    (existsAt : ExistsAt (traceAt Y) p Q k allHits l (16*d) (Fintype.card I)) :
    Check Y p Q k allHits l d := by
  obtain ⟨D,size,few⟩ := existsAt
  obtain ⟨F,sub⟩ := pad (U := traceAt Y) (p := p) (k := k) (allHits := allHits) size
  have large := fits_size (M := M) (Q := Q) (l := l)
  exact check_iff.mpr (Empirical.matrix_ok (v := F) pos
    ((Nat.mul_le_mul_left _ (count_bad.1.trans (card_le_card sub))).trans few) (by omega))

theorem extract (ok : Check Y p Q k allHits l d) (enough : 16*n*Batches.width Q ≤ d) :
    ExistsAt (traceAt Y) p Q k allHits l n (Fintype.card I) := by
  have large := fits_size (M := M) (Q := Q) (l := l)
  obtain ⟨F,le⟩ := (check_iff.mp ok).extract (by omega)
  refine ⟨entries F,card_image_le.trans_eq (by rw [card_univ,Fintype.card_fin]),?_⟩
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 16)
  rw [← mul_assoc]
  refine (Nat.mul_le_mul_left _ count_bad.2).trans ?_
  rw [← mul_assoc]
  exact (Nat.mul_le_mul_right _ enough).trans le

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
