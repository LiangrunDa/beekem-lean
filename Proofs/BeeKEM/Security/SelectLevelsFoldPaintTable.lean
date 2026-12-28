module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPaintTag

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

abbrev Node (s d Q : Nat) := Fin s × Fin d × Bool × Slot Q

def trace (Y : I → Pair M) (data : Fin s₀ → Fin d → I) (x : Node s₀ d Q) :=
  Y (data x.1 x.2.1) x.2.2.1

def included (Y : I → Pair M) (p : 0 < u) (k : Nat) (allHits : Bool)
    (data : Fin s₀ → Fin d → I) (H : Finset (Fin s₀)) (x : Node s₀ d Q) :=
  x.1 ∈ H ∧ Twin.Rank.score allHits p k x.2.2.2 (trace Y data x)

def requirement (Y : I → Pair M) (p : 0 < u) (k : Nat)
    (data : Fin s₀ → Fin d → I) (v : Addr M Q) (b : Bool) (x : Node s₀ d Q) :=
  request p k x.2.2.2 (trace Y data x) v b

def colorable (Y : I → Pair M) (p : 0 < u) (Q k : Nat) (allHits : Bool)
    (data : Fin s₀ → Fin d → I) (H : Finset (Fin s₀)) (l : Nat) :=
  Can (V := Addr M Q) (requirement Y p k data) (included Y p k allHits data H) l

theorem color_iff :
    colorable Y p Q k allHits data H l ↔
      ∃ F : Plans M Q l, ∀ a ∈ H, ∀ j, data a j ∈ pool Y p Q k allHits l F := by
  rw [colorable,can_iff]
  constructor
  · rintro ⟨D,pass⟩
    exact ⟨D,fun a ha j ↦ mem_pool.mpr fun b i h ↦ pass (a,j,b,i) ⟨ha,h⟩⟩
  rintro ⟨D,pass⟩
  refine ⟨D,?_⟩
  rintro ⟨a,j,b,i⟩ ⟨ha,h⟩
  exact mem_pool.mp (pass a ha j) b i h

def keeps (Y : I → Pair M) (p : 0 < u) (Q k : Nat) (allHits : Bool) (l : Nat)
    (data : Fin s₀ → Fin d → I) :=
  ∃ H : Finset (Fin s₀), s₀ ≤ 2*H.card ∧ colorable Y p Q k allHits data H l

theorem keeps_iff :
    keeps Y p Q k allHits l data ↔
      data ∈ Empirical.trainable (Empirical.blocks (pool Y p Q k allHits l) d) s₀ := by
  rw [Empirical.trainable_iff]
  simp only [keeps,color_iff]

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
