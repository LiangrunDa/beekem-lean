module

public import Proofs.BeeKEM.Security.SelectLevelsFoldTwinMasks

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

namespace Twin

open Neighborhood (Coord value)
open Common.Pack (Labeling)
open PairCount (traceAt)

variable {tag₀ : PairCount.Side I → Slot Q → Fin l}

def missing (F₀ : Fin l → Mask M Q) (p : 0 < u) (k : Nat) (t : Transcript (User M)) :=
  ¬ obstruction p Q k t ∧ ∃ i : Slot Q, Screen.Accept k i.val t ∧ ¬ ∃ j, Covers (F₀ j) p k i t

variable [Fintype I]
noncomputable def lossSet (Y : I → Pair M) (p : 0 < u) (k : Nat) (F₀ : Fin l → Mask M Q) :
    Finset (PairCount.Side I) := by
  classical
  exact univ.filter fun x ↦ missing F₀ p k (traceAt Y x)

theorem loss_iff {x : PairCount.Side I} {F₀ : Fin l → Mask M Q} :
    x ∈ lossSet Y p k F₀ ↔ missing F₀ p k (traceAt Y x) := by
  classical
  simp [lossSet]

theorem select (Y : I → Pair M) (p : 0 < u) (k : Nat) (tag₀ : PairCount.Side I → Slot Q → Fin l) :
    ∃ F₀ : Fin l → Mask M Q, (lossSet Y p k F₀).card^2 ≤
      l * (M+1+(Q+1)) * (edges Y p k tag₀).card := by
  rw [edges_eq]
  obtain ⟨T,le⟩ := Biclique.select (takeAt Y p k tag₀) (banAt Y p k tag₀)
  rw [Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin] at le
  refine ⟨mask T,le_trans (Nat.pow_le_pow_left (card_le_card ?_) 2) le⟩
  intro x yes
  obtain ⟨clear,i,hit,no⟩ := loss_iff.mp yes
  exact (Biclique.fail_iff ..).mpr fun ok ↦ no ⟨_,(fit_iff T x).mp ok i ⟨clear,hit⟩⟩

theorem choose_labels (Y : I → Pair M) (p : 0 < u) (k : Nat)
    (F₀ : Fin l → Mask M Q) (pos : 0 < l) :
    ∃ tag₀ : PairCount.Side I → Slot Q → Fin l,
      (edges Y p k tag₀).card ≤ 4 * Fintype.card I * (lossSet Y p k F₀).card := by
  classical
  let tag₀ := fun (x : PairCount.Side I) (i : Slot Q) ↦
    if h : ∃ j, Covers (F₀ j) p k i (traceAt Y x) then h.choose else ⟨0,pos⟩
  refine ⟨tag₀,?_⟩
  rw [edges_eq]
  refine (Biclique.reverse _ _ (bitsOf F₀)).trans (Nat.mul_le_mul ?_ (card_le_card ?_))
  · rw [Fintype.card_prod,Fintype.card_bool]
    exact le_of_eq (by ring)
  intro x bad
  apply loss_iff.mpr
  by_contra no
  apply (Biclique.fail_iff ..).mp bad
  apply (fit_iff _ _).mpr
  rw [decode]
  intro i h
  have mem : ∃ j, Covers (F₀ j) p k i (traceAt Y x) :=
    by_contra fun miss ↦ no ⟨h.1,i,h.2,miss⟩
  unfold tag₀
  rw [dite_eq_left mem]
  exact mem.choose_spec

end Twin

end Panel

end Census

end Choice

end Local

end Certificates

end UniformTests

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
