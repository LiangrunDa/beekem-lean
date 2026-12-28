module

public import Proofs.BeeKEM.Security.SelectLevelsFoldMaxColorGraph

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

variable {J : Nat → Type} {Z : ∀ z, Nat → J z → Pair (m z)} [∀ z, Fintype (J z)]

variable {W : Attention.Law m}

def outcome (Y : I → Pair M) (p : 0 < u) (Q k l a : Nat)
    (t : Fin (batches M Q l) → Fin (width a) → I) :=
  (graph (fun i j ↦ Y (t i j)) p Q k).check l a

def Counts (q : Nat → Nat) (Z : ∀ z, Nat → J z → Pair (m z)) :=
  ∀ R, PolyBound R → ∃ L, PolyBound L ∧ ∃ t, ∀ z ≥ t, ∀ k, 1 ≤ k → k ≤ q z+2 →
    Some (outcome (Z z k) (Varying.positive q z) (q z) k (L z) (R z))

theorem counts_iff : Counts q Z ↔ Tested largest.some q Z := Iff.rfl

theorem of_low (pos : 0 < Fintype.card I)
    (low : ∀ D : Book M Q l, within Y p k D r₀) :
    Most (outcome Y p Q k l r₀) :=
  sufficient largest.some pos low

theorem fixed (pos : 0 < Fintype.card I) (ok : Some (outcome Y p Q k l r₀)) :
    ∃ D : Book M Q l, r₀*Tally.distance (flags Y p k D) ≤ 3*Fintype.card I :=
  extract (X := largest.some) pos ok

theorem stronger (ok : Uniformly q Z) (R : Nat → Nat) (pr : PolyBound R) (pl : PolyBound L) :
    ∃ t, ∀ z ≥ t, ∀ k, 1 ≤ k → k ≤ q z+2 →
      Most (accept maximal.all (Z z k) (Varying.positive q z) (q z) k (L z) (R z)) := by
  obtain ⟨t,h⟩ := ok R pr L pl
  exact ⟨t,fun z hz k pos cap ↦ h z hz k pos cap maximal.all⟩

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
