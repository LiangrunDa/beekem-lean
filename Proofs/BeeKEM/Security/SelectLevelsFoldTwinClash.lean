module

public import Proofs.BeeKEM.Security.SelectLevelsFoldBicliqueWire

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

def activeAt (Y : I → Pair M) (p : 0 < u) (k : Nat) (x : PairCount.Side I) (i : Slot Q) :=
  ¬ obstruction p Q k (traceAt Y x) ∧ Screen.Accept k i.val (traceAt Y x)

variable (Y : I → Pair M) (p : 0 < u) (k : Nat) (tag₀ : PairCount.Side I → Slot Q → Fin l)

def clash (x y : PairCount.Side I) :=
  ∃ i j, activeAt Y p k x i ∧ activeAt Y p k y j ∧ tag₀ x i = tag₀ y j ∧
    ¬ (TracePlan.required p i (traceAt Y x)).leaves.OutsideWallet (traceAt Y y).log k

def takeAt (v : Fin l × Coord M Q) (x : PairCount.Side I) :=
  ∃ i, activeAt Y p k x i ∧ tag₀ x i = v.1 ∧
    value (TracePlan.required p i (traceAt Y x)).leaves v.2 = true

def banAt (v : Fin l × Coord M Q) (y : PairCount.Side I) :=
  ∃ j, activeAt Y p k y j ∧ tag₀ y j = v.1 ∧
    Labeling.permitted k (traceAt Y y) v.2 = false

theorem clash_iff (x y : PairCount.Side I) :
    Biclique.Clash (takeAt Y p k tag₀) (banAt Y p k tag₀) x y ↔ clash Y p k tag₀ x y := by
  constructor
  · rintro ⟨v,⟨i,hi,ti,on⟩,j,hj,tj,off⟩
    exact ⟨i,j,hi,hj,ti.trans tj.symm,fun safe ↦
      Bool.noConfusion ((Labeling.wallet_iff_permitted.mp safe v.2 on).symm.trans off)⟩
  rintro ⟨i,j,hi,hj,eq,denied⟩
  rw [Labeling.wallet_iff_permitted] at denied
  push Not at denied
  obtain ⟨v,on,no⟩ := denied
  exact ⟨(tag₀ y j,v),⟨i,hi,eq,on⟩,j,hj,rfl,by simpa using no⟩

noncomputable def edges [Fintype I] : Finset (PairCount.Side I × PairCount.Side I) := by
  classical
  exact univ.filter fun z ↦ clash Y p k tag₀ z.1 z.2

theorem edges_eq [Fintype I] :
    edges Y p k tag₀ = Biclique.edges (takeAt Y p k tag₀) (banAt Y p k tag₀) := by
  classical
  ext x
  simp only [edges,Biclique.edges,mem_filter,clash_iff]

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
