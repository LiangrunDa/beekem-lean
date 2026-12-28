module

public import Proofs.BeeKEM.Security.SelectLevelsFoldMaxColorSets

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

abbrev Site (s n : Nat) := Fin s × Fin n × Bool
abbrev Point (s n Q : Nat) := Site s n × Slot Q

variable {A₁ : Finset (Site s₀ n)} {v w : Point s₀ n Q}

def endpoint (data : Rows M s₀ n) (x : Site s₀ n) := data x.1 x.2.1 x.2.2

def active (data : Rows M s₀ n) (k : Nat) (x : Point s₀ n Q) :=
  Screen.Accept k x.2.val (endpoint data x.1)

def ask (data : Rows M s₀ n) (p : 0 < u) (k : Nat)
    (a : Addr M Q) (b : Bool) (x : Point s₀ n Q) :=
  request p k x.2 (endpoint data x.1) a b

theorem edge (run : Replay.RealLog Q p k (endpoint data w.1)) :
    Coloring.edge (ask data p k) v w ↔
      intersects p k v.2 w.2 (endpoint data v.1) (endpoint data w.1) :=
  request_iff run

def realizes (data : Rows M s₀ n) (p : 0 < u) (k : Nat)
    (D : Book M Q l) (A : Finset (Site s₀ n)) :=
  ∀ x, x ∈ A ↔ ¬omitted p k D (endpoint data x)

theorem satisfied_iff {x : Site s₀ n} :
    satisfied (ask data p k) (active data k) D₀ x ↔ ¬omitted p k D₀ (endpoint data x) := by
  simp only [omitted,not_exists,not_and,not_not]
  rfl

theorem maximal_realized (h : Coloring.Maximal (ask (Q := Q) data p k) (active data k) l A₁) :
    ∃ D : Book M Q l, realizes data p k D A₁ := by
  obtain ⟨D,ok⟩ := h.realize
  exact ⟨D,fun x ↦ (ok x).trans satisfied_iff⟩

def erased (A : Finset (Site s₀ n)) (j : Fin s₀) (b : Bool) (i : Fin n) :=
  decide ((j,i,b) ∉ A)

def balanced (a : Nat) (A : Finset (Site s₀ n)) := Pass a (erased A)

theorem counts (a : Nat) (A : Finset (Site s₀ n)) : balanced a A ↔
    s₀ ≤ 2*(univ.filter fun j : Fin s₀ ↦ a * Nat.dist
      (univ.filter fun i : Fin n ↦ (j,i,true) ∉ A).card
      (univ.filter fun i : Fin n ↦ (j,i,false) ∉ A).card ≤ 2*n).card := by
  simp only [balanced,Pass,Tally.distance,yes,erased,decide_eq_true_eq]

theorem erased_eq (ok : realizes data p k D₀ A₁) :
    erased A₁ = fun j ↦ flags (data j) p k D₀ := by
  funext j b i
  rw [Bool.eq_iff_iff,erased,decide_eq_true_eq,flags,Census.marked]
  change (¬ (j,i,b) ∈ A₁) ↔ omitted p k D₀ (endpoint data (j,i,b))
  rw [ok,not_not]

theorem balanced_iff (ok : realizes data p k D₀ A₁) :
    balanced r₀ A₁ ↔ agrees p k r₀ D₀ data := by
  rw [balanced,erased_eq ok,agrees]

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
