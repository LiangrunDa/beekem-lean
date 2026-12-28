module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRotateGraph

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

variable {J : Nat → Type} {Z : ∀ z, Nat → J z → Pair (m z)} [∀ z, Fintype (J z)]

variable {W : Attention.Law m}

variable {R : Nat → Nat} {X : Selection}

def Uniformly (q : Nat → Nat) (Z : ∀ z, Nat → J z → Pair (m z)) :=
  ∀ R, PolyBound R → ∀ L, PolyBound L → ∃ t, ∀ z ≥ t, ∀ k, 1 ≤ k → k ≤ q z+2 →
    ∀ X : Selection, Rotation.Most (process X (Z z k) (Varying.positive q z) (q z) k (L z) (R z))

def Tested (X : Selection) (q : Nat → Nat) (Z : ∀ z, Nat → J z → Pair (m z)) :=
  ∀ R, PolyBound R → ∃ L, PolyBound L ∧ ∃ t, ∀ z ≥ t, ∀ k, 1 ≤ k → k ≤ q z+2 →
    Rotation.Often (process X (Z z k) (Varying.positive q z) (q z) k (L z) (R z))

theorem swaps_poly (pm : PolyBound m) (pq : PolyBound q)
    (pl : PolyBound L) (pr : PolyBound R) :
    PolyBound (fun z ↦ 2*batches (m z) (q z) (L z) * half (R z)) := by
  have hp : PolyBound (fun z ↦ half (R z)) := by
    simpa only [half,pow_two] using
      ((PolyBound.const 32).mul (pr.mul pr)).add (PolyBound.const 1)
  have hb := Frequencies.Learned.Matrices.samples_poly pm pq pl hp
  simpa only [mul_assoc] using (PolyBound.const 2).mul hb

theorem samples_poly (pm : PolyBound m) (pq : PolyBound q)
    (pl : PolyBound L) (pr : PolyBound R) :
    PolyBound (fun z ↦ 2*batches (m z) (q z) (L z) * (half (R z)+half (R z))) := by
  let h := swaps_poly pm pq pl pr
  simpa only [mul_add] using h.add h

theorem necessary (cards : ∀ z, 0 < Fintype.card (J z)) (ok : Every q Z) :
    Uniformly q Z := by
  intro R pr L pl
  obtain ⟨d,b,le⟩ := pr
  obtain ⟨t,low⟩ := ok L pl d
  refine ⟨max b t,fun z hz k pos cap X ↦ sufficient X (cards z) ?_⟩
  obtain ⟨hb,ht⟩ := max_le_iff.mp hz
  exact fun D ↦ (Nat.mul_le_mul_right _ (le z hb)).trans (low z ht k pos cap D)

theorem Uniformly.tested (ok : Uniformly q Z) (cards : ∀ z, 0 < Fintype.card (J z))
    (X : Selection) : Tested X q Z := by
  intro R pr
  obtain ⟨t,h⟩ := ok R pr _ (PolyBound.const 1)
  exact ⟨_,PolyBound.const 1,t,fun z hz k pos cap ↦ (h z hz k pos cap X).often (cards z)⟩

theorem Tested.one (ok : Tested X q Z) (cards : ∀ z, 0 < Fintype.card (J z)) :
    One q Z := by
  intro a
  have pow : PolyBound (fun z ↦ z^a) := ⟨a,0,fun _ _ ↦ le_rfl⟩
  obtain ⟨L,pl,t,high⟩ := ok _ ((PolyBound.const 3).mul pow)
  refine ⟨L,pl,t,fun z hz k pos cap ↦ ?_⟩
  obtain ⟨D,low⟩ := extract (cards z) (high z hz k pos cap)
  refine ⟨D,Nat.le_of_mul_le_mul_left ?_ (by decide : 0 < 3)⟩
  rw [← mul_assoc]
  exact low

theorem equivalences {E : Prop} (cards : ∀ z, 0 < Fintype.card (J z))
    (forward : E → Every q Z) (back : One q Z → E) :
    (E ↔ Uniformly q Z) ∧ ∀ X, E ↔ Tested X q Z := by
  have high := fun h ↦ necessary cards (forward h)
  exact ⟨⟨high,fun ok ↦ back ((ok.tested cards largest).one cards)⟩,
    fun X ↦ ⟨fun h ↦ (high h).tested cards X,fun ok ↦ back (ok.one cards)⟩⟩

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
