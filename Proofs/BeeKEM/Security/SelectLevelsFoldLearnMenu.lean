module

public import Proofs.BeeKEM.Security.SelectLevelsFoldLearnEstimate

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

abbrev Plans (M Q l : Nat) := Fin l → Addr M Q → Bool

def covers (p : 0 < u) (k : Nat) (allHits : Bool)
    (F : Plans M Q l) (t : Pair M) :=
  ∀ b (i : Slot Q), Twin.Rank.score allHits p k i (t b) →
    ∃ j, ∀ v bit, request p k i (t b) v bit → F j v = bit

noncomputable def pool (Y : I → Pair M) (p : 0 < u) (Q k : Nat) (allHits : Bool)
    (l : Nat) (F : Plans M Q l) : Finset I := by
  classical
  exact univ.filter fun j ↦ covers p k allHits F (Y j)

theorem mem_pool {j : I} :
    j ∈ pool Y p Q k allHits l B₁ ↔ covers p k allHits B₁ (Y j) := by
  classical
  simp only [pool,mem_filter,mem_univ,true_and]

theorem plans_size : Fintype.card (Plans M Q l) = 2^(area M Q*l) := by
  unfold Plans
  rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_bool,volume,Fintype.card_fin,← pow_mul]

def batches (M Q l : Nat) := area M Q*l+3

theorem fits_size :
    4*(Fintype.card (Plans M Q l)+1) ≤ 2^(batches M Q l) := by
  rw [plans_size,batches,pow_add]
  have pos := Nat.two_pow_pos (area M Q*l)
  norm_num
  omega

noncomputable def learn (p : 0 < u) (Q k : Nat) (allHits : Bool) (l : Nat)
    (data : Empirical.Batch (Pair M) s₀ d) : Plans M Q l := by
  classical
  exact Empirical.argbest fun F ↦
    (univ.filter fun b ↦ ∀ j, covers p k allHits F (data b j)).card

theorem train_eq (data : Empirical.Batch I s₀ d) :
    Empirical.train (pool Y p Q k allHits l) data =
      learn p Q k allHits l (d := d) (fun b i ↦ Y (data b i)) := by
  classical
  unfold Empirical.train Empirical.pick learn
  apply congrArg Empirical.argbest
  funext F
  unfold Empirical.count
  apply congrArg Finset.card
  ext b
  simp only [mem_filter,Empirical.block_mem,mem_pool]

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
