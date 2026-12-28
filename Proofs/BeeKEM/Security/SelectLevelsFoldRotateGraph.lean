module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRotateStable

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

namespace Swaps

open Empirical.Paired
open Empirical.Paired.Rotation (Grid)
variable {C₀ : Selection} {j₀ t₀ : Nat} {mat : Grid I s₀ n}

def rows (Y : I → Pair M) (mat : Grid I s₀ n) : Rows M (2*s₀) (n+n) :=
  fun j i ↦ Y (Fin.append (mat j).1 (mat j).2 i)

def verdict (C : Selection) (Y : I → Pair M) (p : 0 < u) (Q k l a : Nat)
    (mat : Grid I s₀ n) (r t : Nat) :=
  ∃ A, C.valid Q k l p (rows Y mat) A ∧ Rotation.test a n r t (erased A)

omit [Fintype I] in
theorem optimal_graph : verdict largest Y p Q k l r₀ mat j₀ t₀ ↔
    ∃ A, (graph (rows Y mat) p Q k).fewest l A ∧ Rotation.test r₀ n j₀ t₀ (erased A) :=
  Iff.rfl

omit [Fintype I] in
theorem connect : verdict C₀ Y p Q k l r₀ mat j₀ n ↔
    verdict C₀ Y p Q k l r₀ mat (j₀+1) 0 :=
  exists_congr fun _ ↦ and_congr_right fun _ ↦ Rotation.test_next

omit [Fintype I] in
theorem realized_flags {A : Finset (Site (2*s₀) (n+n))}
    (ok : realizes (rows Y mat) p k D₀ A) :
    erased A = Rotation.matrix (flags Y p k D₀) mat := by
  rw [erased_eq ok]
  rfl

omit [Fintype I] in
theorem all (C : Selection) :
    Rotation.accepts (s := s₀) (n := n) (fun D : Book M Q l ↦ flags Y p k D) r₀
      (verdict C Y p Q k l r₀) := by
  intro m r t h
  obtain ⟨A,valid⟩ := C.exists_set Q k l p (rows Y m)
  obtain ⟨D,rep⟩ := C.represented valid
  refine ⟨A,valid,?_⟩
  rw [realized_flags rep]
  exact h D

omit [Fintype I] in
theorem first (h : verdict C₀ Y p Q k l r₀ mat 0 0) :
    ∃ D : Book M Q l, Rotation.test r₀ n 0 0 (Rotation.matrix (flags Y p k D) mat) := by
  obtain ⟨A,valid,ok⟩ := h
  obtain ⟨D,rep⟩ := C₀.represented valid
  rw [realized_flags rep] at ok
  exact ⟨D,ok⟩

def half (a : Nat) := 32*a^2+1

def process (C : Selection) (Y : I → Pair M) (p : 0 < u) (Q k l a : Nat) :
    Grid I (batches M Q l) (half a) → Nat → Nat → Prop :=
  verdict C Y p Q k l a

theorem many (M Q l : Nat) :
    4*Fintype.card (Book M Q l) ≤ 2^(2*batches M Q l) :=
  (number M Q l).trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem sufficient (C : Selection) (pos : 0 < Fintype.card I)
    (low : ∀ D : Book M Q l, within Y p k D r₀) :
    Rotation.Most (process C Y p Q k l r₀) :=
  Rotation.sufficient pos (Nat.succ_pos _) (Nat.le_succ _) (many M Q l)
    (all C) low

theorem extract (pos : 0 < Fintype.card I)
    (pass : Rotation.Often (process C₀ Y p Q k l r₀)) :
    ∃ D : Book M Q l, r₀*Tally.distance (flags Y p k D) ≤ 3*Fintype.card I :=
  Rotation.extract pos (Nat.succ_pos _) (Nat.le_succ _) (many M Q l)
    (all C₀) (fun _ ↦ first) (fun _ _ ↦ connect) pass

end Swaps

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
