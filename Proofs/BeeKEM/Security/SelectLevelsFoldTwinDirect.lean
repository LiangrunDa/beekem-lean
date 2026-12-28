module

public import Proofs.BeeKEM.Security.SelectLevelsFoldTwinSharp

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

variable {J : Nat → Type} {Z : ∀ z, Nat → J z → Pair (m z)}
    {W : Attention.Law m} {A₀ : PublicEvent m}

variable [∀ z, Fintype (J z)]

open Typical.Balance (conflict)
open Typical.Balance.Coverage (misses Tracks)
open Attention (mass)

noncomputable def direct [Fintype I] (Y : I → Pair M) (p : 0 < u) (Q k : Nat) :
    Finset (PairCount.Side I × PairCount.Side I) := by
  classical
  exact univ.filter fun e ↦
    ∃ i j : Slot Q, Screen.Accept k i.val (traceAt Y e.1) ∧ Screen.Accept k j.val (traceAt Y e.2) ∧
      ¬ (TracePlan.required p i (traceAt Y e.1)).leaves.OutsideWallet (traceAt Y e.2).log k

def Direct (q : Nat → Nat) (Z : ∀ z, Nat → J z → Pair (m z)) :=
  ∀ d : Nat, ∃ t : Nat, ∀ z ≥ t, ∀ k, 1 ≤ k → k ≤ q z+2 →
    z^d * (direct (Z z k) (Varying.positive q z) (q z) k).card ≤ Fintype.card (J z)^2

theorem one [Fintype I] (Y : I → Pair M) (p : 0 < u) (k : Nat)
    (tag₀ : PairCount.Side I → Slot Q → Fin 1) :
    allEdges Y p k tag₀ = direct Y p Q k := by
  classical
  ext e
  rw [allEdges,direct,mem_filter,mem_filter]
  exact and_congr_right fun _ ↦ ⟨fun ⟨i,j,a,b,_,no⟩ ↦ ⟨i,j,a,b,no⟩,
    fun ⟨i,j,a,b,no⟩ ↦ ⟨i,j,a,b,Subsingleton.elim _ _,no⟩⟩

theorem direct_iff : Direct q Z ↔ Cross q (fun _ ↦ 1) Z := by
  constructor
  · intro ok d
    obtain ⟨t,few⟩ := ok d
    refine ⟨t,fun z hz k pos cap ↦ ⟨fun _ _ ↦ 0,?_⟩⟩
    rw [one]
    exact few z hz k pos cap
  intro ok d
  obtain ⟨t,few⟩ := ok d
  refine ⟨t,fun z hz k pos cap ↦ ?_⟩
  obtain ⟨tag₀,le⟩ := few z hz k pos cap
  rwa [one] at le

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
