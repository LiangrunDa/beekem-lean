module

public import Proofs.BeeKEM.Security.SelectLevelsFoldMaxColorSelect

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

structure Graph (s n Q : Nat) where
  target : Point s n Q → Prop
  conflict : Point s n Q → Point s n Q → Prop

def Graph.colors (G : Graph s₀ n Q) (l : Nat) (A : Finset (Site s₀ n)) :=
  ∃ tag : {x // x.1 ∈ A ∧ G.target x} → Fin l,
    ∀ v w, G.conflict v.val w.val → tag v ≠ tag w

def Graph.fewest (G : Graph s₀ n Q) (l : Nat) (A : Finset (Site s₀ n)) :=
  G.colors l A ∧ ∀ B, G.colors l B → B.card ≤ A.card

def Graph.check (G : Graph s₀ n Q) (l a : Nat) :=
  ∃ A, G.fewest l A ∧ balanced a A

def graph (data : Rows M s₀ n) (p : 0 < u) (Q k : Nat) : Graph s₀ n Q :=
  ⟨active data k,Coloring.edge (ask data p k)⟩

theorem graph_iff :
    (graph data p Q k).check l r₀ ↔ largest.some.result Q k l r₀ p data := Iff.rfl

theorem graph_only {M' u' k' : Nat} {q₀ : 0 < u'} {other : Rows M' s₀ n}
    (visible : ∀ x : Point s₀ n Q, active data k x ↔ active other k' x)
    (same : ∀ (x y : Point s₀ n Q) (_ : active data k x) (_ : active data k y),
      (Coloring.edge (ask data p k) x y ∨ Coloring.edge (ask data p k) y x) ↔
      (Coloring.edge (ask other q₀ k') x y ∨ Coloring.edge (ask other q₀ k') y x)) :
    (graph data p Q k).check l r₀ ↔ (graph other q₀ Q k').check l r₀ := by
  have eq (A : Finset (Site s₀ n)) :
      (graph data p Q k).colors l A ↔ (graph other q₀ Q k').colors l A := by
    constructor
    · rintro ⟨tag,h⟩
      let f := fun x : {x : Point s₀ n Q // x.1 ∈ A ∧ active other k' x} ↦
        (⟨x.val,x.property.1,(visible _).mpr x.property.2⟩ :
          {x : Point s₀ n Q // x.1 ∈ A ∧ active data k x})
      refine ⟨fun x ↦ tag (f x),fun x y e ↦ ?_⟩
      rcases (same x y (f x).property.2 (f y).property.2).mpr (.inl e) with left|right
      · exact h (f x) (f y) left
      exact (h (f y) (f x) right).symm
    rintro ⟨tag,h⟩
    let f := fun x : {x : Point s₀ n Q // x.1 ∈ A ∧ active data k x} ↦
      (⟨x.val,x.property.1,(visible _).mp x.property.2⟩ :
        {x : Point s₀ n Q // x.1 ∈ A ∧ active other k' x})
    refine ⟨fun x ↦ tag (f x),fun x y e ↦ ?_⟩
    rcases (same x y x.property.2 y.property.2).mp (.inl e) with left|right
    · exact h (f x) (f y) left
    exact (h (f y) (f x) right).symm
  simp only [Graph.check,Graph.fewest,eq]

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
