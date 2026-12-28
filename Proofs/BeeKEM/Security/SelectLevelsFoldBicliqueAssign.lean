module

public import Proofs.BeeKEM.Security.SelectLevelsFoldBicliqueTable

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

namespace PairCount

abbrev Side (I : Type) := I × Bool

def traceAt (Y : I → Pair M) (x : Side I) := Y x.1 x.2

def selected (Y : I → Pair M) (p : 0 < u) (k : Nat) (x : Side I) (r i : Slot Q) :=
  let t := traceAt Y x
  ¬ obstruction p Q k t ∧ Screen.Accept k i.val t ∧ Screen.Marked i.val (record r.val t)

def requirement (C : Fin w → Encoder M Q N) (p : 0 < u) (k : Nat)
    (t : Transcript (User M)) (r i : Slot Q) (j : Fin w) :=
  let D := inspected (C j) (record r.val t)
  (D.invert p k i t,D.keep p k i t)

structure Assignment (Y : I → Pair M) (p : 0 < u) (k : Nat)
    (C : Fin w → Encoder M Q N) (l : Nat) where
  atRequest : ∀ (x : Side I) (r i : Slot Q), selected Y p k x r i → Fin l × Fin w

variable (D : Assignment Y p k C l)

def needs (v : Fin l × User N) (x : Side I) :=
  ∃ (r i : Slot Q) (h : selected Y p k x r i),
    let a := D.atRequest x r i h
    a.1 = v.1 ∧ v.2 ∈ (requirement C p k (traceAt Y x) r i a.2).1

def forbids (v : Fin l × User N) (x : Side I) :=
  ∃ (r i : Slot Q) (h : selected Y p k x r i),
    let a := D.atRequest x r i h
    a.1 = v.1 ∧ v.2 ∈ (requirement C p k (traceAt Y x) r i a.2).2

def row (T : Finset (Fin l × User N)) (j : Fin l) :=
  univ.filter fun v ↦ (j,v) ∈ T

theorem satisfied {x : Side I} {T : Finset (Fin l × User N)}
    (ok : Biclique.Fits (needs D) (forbids D) T x)
    (r i : Slot Q) (h : selected Y p k x r i) :
    let a := D.atRequest x r i h
    let f := requirement C p k (traceAt Y x) r i a.2
    f.1 ⊆ row T a.1 ∧ Disjoint (row T a.1) f.2 := by
  intro a f
  constructor
  · intro v hv
    exact mem_filter.mpr ⟨mem_univ _,(ok (a.1,v)).1 ⟨r,i,h,rfl,hv⟩⟩
  apply disjoint_left.mpr
  intro v on off
  exact (ok (a.1,v)).2 ⟨r,i,h,rfl,off⟩ (mem_filter.mp on).2

theorem retained {x : Side I} {T : Finset (Fin l × User N)}
    (run : Replay.RealLog Q p k (traceAt Y x)) (fast : ∀ j, (C j).Within d)
    (ok : Biclique.Fits (needs D) (forbids D) T x) :
    ¬ extra (make C (row T) fast) p k (traceAt Y x) := by
  rintro ⟨⟨i,hit,r,seen,_,miss⟩,clear⟩
  have h : selected Y p k x r i := ⟨clear,hit,seen⟩
  let a := D.atRequest x r i h
  let t := traceAt Y x
  have good : Covers (((C a.2).policy i (row T a.1)).atLog (record r.val t)) p k i t :=
    ((inspected (C a.2) (record r.val t)).covered_iff p k i (row T a.1) t run hit).mpr
      (satisfied D ok r i h)
  apply miss
  refine ⟨index Q w l (i,a.2,a.1),?_⟩
  change Covers (((menu C (row T) fast).entry (index Q w l (i,a.2,a.1))).atLog
    (record r.val t)) p k i t
  rw [at_index]
  exact good

end PairCount

end Panel

end Census

end Choice

end Local

end Certificates

end UniformTests

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
