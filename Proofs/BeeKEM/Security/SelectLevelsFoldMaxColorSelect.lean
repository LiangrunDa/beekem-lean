module

public import Proofs.BeeKEM.Security.SelectLevelsFoldMaxColorData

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

namespace Difference

open RunBook.Restriction
open RunBook.Restriction.Personal (some_cut)

open Branching

variable [Fintype I] {D₀ : Book M Q l} {y : Transcript (User M)}

namespace Sampling

open Empirical.Paired (Pass Most Some)
open Frequencies.Learned (batches fits_size)
variable {s₀ r₀ : Nat}

namespace Deletion

open Branching.Coloring (Can retains satisfied)
open Frequencies.Learned.Matrices (intersects request_iff)
variable {data : Rows M s₀ n}
variable {A₁ : Finset (Site s₀ n)} {v w : Point s₀ n Q}

structure Selection where
  valid : ∀ {M u s n}, (Q k l : Nat) → 0 < u → Rows M s n → Finset (Site s n) → Prop
  exists_set : ∀ {M u s n} (Q k l : Nat) (p : 0 < u) (data : Rows M s n),
    ∃ A, valid Q k l p data A
  represented : ∀ {M u s n Q k l} {p : 0 < u} {data : Rows M s n} {A : Finset (Site s n)},
    valid Q k l p data A → ∃ D : Book M Q l, realizes data p k D A

def maximal : Selection where
  valid Q k l p data A := Coloring.Maximal (ask (Q := Q) data p k) (active data k) l A
  exists_set Q k l p data := by
    obtain ⟨A,h⟩ := Coloring.largest_exists (ask (Q := Q) data p k) (active data k) l
    exact ⟨A,h.maximal⟩
  represented := maximal_realized

def largest : Selection where
  valid Q k l p data A := Coloring.Largest (ask (Q := Q) data p k) (active data k) l A
  exists_set Q k l p data := Coloring.largest_exists (ask (Q := Q) data p k) (active data k) l
  represented h := maximal_realized h.maximal

def Selection.all (C : Selection) : MatrixTest where
  result Q k l a p data := ∀ A, C.valid Q k l p data A → balanced a A
  all p data h A good := by
    obtain ⟨D,rep⟩ := C.represented good
    exact (balanced_iff rep).mpr (h D)
  one p data h := by
    obtain ⟨A,good⟩ := C.exists_set _ _ _ p data
    obtain ⟨D,rep⟩ := C.represented good
    exact ⟨D,(balanced_iff rep).mp (h A good)⟩

def Selection.some (C : Selection) : MatrixTest where
  result Q k l a p data := ∃ A, C.valid Q k l p data A ∧ balanced a A
  all p data h := by
    obtain ⟨A,good⟩ := C.exists_set _ _ _ p data
    obtain ⟨D,rep⟩ := C.represented good
    exact ⟨A,good,(balanced_iff rep).mpr (h D)⟩
  one p data h := by
    obtain ⟨A,good,ok⟩ := h
    obtain ⟨D,rep⟩ := C.represented good
    exact ⟨D,(balanced_iff rep).mp ok⟩

theorem extremal :
    maximal.all.result Q k l r₀ p data → largest.all.result Q k l r₀ p data :=
  fun ok A h ↦ ok A (Coloring.Largest.maximal h)

theorem possible :
    largest.some.result Q k l r₀ p data → maximal.some.result Q k l r₀ p data :=
  fun ⟨A,h,ok⟩ ↦ ⟨A,Coloring.Largest.maximal h,ok⟩

end Deletion

end Sampling

end Difference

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
