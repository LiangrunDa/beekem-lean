module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPairedQuarter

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

abbrev Rows (M s n : Nat) := Fin s → Fin n → Pair M

def agrees (p : 0 < u) (k a : Nat) (D : Book M Q l) (data : Rows M s₀ n) :=
  Pass a fun j ↦ flags (data j) p k D

structure MatrixTest where
  result : ∀ {M u s n}, (Q k l a : Nat) → 0 < u → Rows M s n → Prop
  all : ∀ {M u s n Q k l a} (p : 0 < u) (data : Rows M s n),
    (∀ D : Book M Q l, agrees p k a D data) → result Q k l a p data
  one : ∀ {M u s n Q k l a} (p : 0 < u) (data : Rows M s n),
    result Q k l a p data → ∃ D : Book M Q l, agrees p k a D data

def every : MatrixTest where
  result Q k l a p data := ∀ D : Book _ Q l, agrees p k a D data
  all _ _ h := h
  one _ _ h := ⟨fun _ _ ↦ false,h _⟩

def existsBook : MatrixTest where
  result Q k l a p data := ∃ D : Book _ Q l, agrees p k a D data
  all _ _ h := ⟨fun _ _ ↦ false,h _⟩
  one _ _ h := h

abbrev Selector := ∀ {M u s n}, (Q k l a : Nat) → 0 < u → Rows M s n → Book M Q l

def chosen (select : Selector) : MatrixTest where
  result Q k l a p data := agrees p k a (select Q k l a p data) data
  all _ _ h := h _
  one _ _ h := ⟨_,h⟩

def width (a : Nat) := 16*a^2+1

def accept (X : MatrixTest) (Y : I → Pair M) (p : 0 < u) (Q k l a : Nat)
    (t : Fin (batches M Q l) → Fin (width a) → I) :=
  X.result Q k l a p (fun i j ↦ Y (t i j))

variable {X : MatrixTest}

theorem number (M Q l : Nat) :
    4*Fintype.card (Book M Q l) ≤ 2^(batches M Q l) :=
  (Nat.mul_le_mul_left 4 (Nat.le_succ _)).trans fits_size

theorem sufficient (X : MatrixTest) (pos : 0 < Fintype.card I)
    (low : ∀ D : Book M Q l, within Y p k D r₀) :
    Most (accept X Y p Q k l r₀) :=
  Empirical.Paired.sufficient (P := fun D ↦ flags Y p k D) pos
    (Nat.succ_pos _) (Nat.le_succ _) (number M Q l) low
    (fun t h ↦ X.all p (fun i j ↦ Y (t i j)) h)

theorem extract (pos : 0 < Fintype.card I) (ok : Some (accept X Y p Q k l r₀)) :
    ∃ D : Book M Q l, r₀*Tally.distance (flags Y p k D) ≤ 3*Fintype.card I :=
  Empirical.Paired.extract (P := fun D ↦ flags Y p k D) pos
    (Nat.succ_pos _) (Nat.le_succ _) (number M Q l) ok
    (fun t h ↦ X.one p (fun i j ↦ Y (t i j)) h)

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
