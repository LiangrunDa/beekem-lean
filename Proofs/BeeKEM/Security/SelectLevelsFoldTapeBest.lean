module

public import Proofs.BeeKEM.Security.SelectLevelsFoldTapeSupport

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
variable {I : Type} [Fintype I]

variable {Y : I → Pair M} {W : Concentration.Weights (Transcript (User M))}
    {s : (Transcript (User M) → Prop) → ℝ}

private theorem minimize {α : Type} (L : Finset α) (ne : L.Nonempty)
    (f : α → ℝ≥0∞) (g : α → ℝ) :
    ∃ B ∈ L, ∀ D ∈ L, f B ≤ f D ∧ (f B = f D → g B ≤ g D) := by
  classical
  obtain ⟨x,hx,low⟩ := L.exists_min_image f ne
  let T := L.filter (fun D ↦ f D = f x)
  obtain ⟨B,hB,best⟩ := T.exists_min_image g ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
  obtain ⟨mem,eq⟩ := mem_filter.mp hB
  exact ⟨B,mem,fun D hd ↦ ⟨eq.trans_le (low D hd),fun tie ↦
    best D (mem_filter.mpr ⟨hd,tie.symm.trans eq⟩)⟩⟩

def Best (W : Concentration.Weights (Transcript (User M)))
    (s : (Transcript (User M) → Prop) → ℝ) (p : 0 < u) (k : Nat)
    (B : Plan M Q c) : Prop :=
  ∀ D : Plan M Q c, W.value (B.rest p k) ≤ W.value (D.rest p k) ∧
    (W.value (B.rest p k) = W.value (D.rest p k) → |s (B.rest p k)| ≤ |s (D.rest p k)|)

theorem Exact.best (H : Exact n Y W s) (p : 0 < u) (Q k : Nat) (pos : 1 ≤ c) :
    ∃ B : Plan M Q c, Best W s p k B := by
  let A : Plan M Q c := ⟨1,Recovery.Vary.one _ _,Recovery.Vary.code _ _,
    fun _ ↦ Menu.empty ..,pos,fun _ _ _ _ ↦ pos⟩
  obtain ⟨L,_,reps⟩ := H.plans p Q k c
  obtain ⟨x,hx,_⟩ := reps A
  obtain ⟨B,_,low⟩ := minimize L ⟨x,hx⟩ (fun D ↦ W.value (D.rest p k))
    (fun D ↦ |s (D.rest p k)|)
  refine ⟨B,fun D ↦ ?_⟩
  obtain ⟨C,mem,equal⟩ := reps D
  have same := equal (fun _ ↦ True)
  simp only [true_and] at same
  rw [same.1,same.2]
  exact low C mem

theorem Best.le {B : Plan M Q c} (best : Best W s p k B) {d : Nat} (le : d ≤ c)
    (D : Plan M Q d) : W.value (B.rest p k) ≤ W.value (D.rest p k) :=
  (best (D.pad le)).1

end Census

end Choice

end Local

end Certificates

end UniformTests

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
