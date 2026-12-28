module

public import Proofs.BeeKEM.Security.SelectLevelsFoldBlockMatrix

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

namespace Rank

open Branching (tree missed fits width child)
variable {U : I → Transcript (User M)} {e : Nat} {allHits : Bool} {F₀ : Fin l → Mask M Q}

namespace Pieces

open Branching
open Components (graph block consistent)
variable {D₀ : Finset (Coord M Q → Bool)}

variable {J : Nat → Type} {Z : ∀ z, Nat → J z → Pair (m z)}
    {W : Attention.Law m} {A₀ : PublicEvent m}

variable [∀ z, Fintype (J z)]

open Typical.Balance (conflict)
open Typical.Balance.Coverage (misses Tracks)
open Attention (mass)

variable {height₀ : Nat → Nat} {plan : Books m q L}

def Matrices (q L : Nat → Nat) (allHits : Bool) (Z : ∀ z, Nat → J z → Pair (m z)) :=
  ∀ a : Nat, ∃ t : Nat, ∀ z ≥ t, ∀ k, 1 ≤ k → k ≤ q z+2 →
    ∃ e, z^a * e ≤ Fintype.card (J z) ∧
      sparseMatrix (traceAt (Z z k)) (Varying.positive q z) (q z) k allHits e (L z)

def Support (q L : Nat → Nat) (allHits : Bool) (Z : ∀ z, Nat → J z → Pair (m z)) :=
  ∀ z k, 1 ≤ k → k ≤ q z+2 →
    sparseMatrix (fun j ↦ Z z k j false) (Varying.positive q z) (q z) k allHits 0 (L z)

theorem Matrices.separate (ok : Matrices q L allHits Z) (pm : PolyBound m) (pq : PolyBound q) :
    Separate q L allHits Z := by
  obtain ⟨b,n,fee⟩ := (number pm pq).add (PolyBound.const 1)
  intro a
  obtain ⟨t,le⟩ := ok (a+b)
  refine ⟨max n t,fun z hz k pos cap ↦ ?_⟩
  obtain ⟨hn,ht⟩ := max_le_iff.mp hz
  obtain ⟨e,small,graphOk⟩ := le z ht k pos cap
  rw [pow_add,mul_assoc] at small
  exact ⟨_,(Nat.mul_le_mul_left _ (Nat.mul_le_mul_right e (fee z hn))).trans small,graphOk.split⟩

theorem Support.matrices (ok : Support q L allHits Z)
    (more : ∀ z k i b, ∃ j, Z z k j false = Z z k i b) :
    Matrices q L allHits Z :=
  fun _ ↦ ⟨0,fun z _ k pos cap ↦ ⟨0,by simp,(both_iff (more z k)).mpr (ok z k pos cap)⟩⟩

theorem support_iff (run : Realized q Z) :
    Support q L true Z ↔ Panel.Clear q Z ∧ Support q L false Z := by
  have eq (z k : Nat) (good : ∀ j, ¬ conflict m q z k (Z z k j false)) :
      sparseMatrix (fun j ↦ Z z k j false) (Varying.positive q z) (q z) k true 0 (L z) ↔
        sparseMatrix (fun j ↦ Z z k j false) (Varying.positive q z) (q z) k false 0 (L z) := by
    unfold sparseMatrix
    have same : Rank.sample (fun j ↦ Z z k j false) (Varying.positive q z) (q z) k true =
        Rank.sample (fun j ↦ Z z k j false) (Varying.positive q z) (q z) k false := by
      ext x
      have h : ¬ obstruction (Varying.positive q z) (q z) k (Z z k x.1 false) := good x.1
      simp [sample_iff,score,h]
    rw [same]
  constructor
  · intro ok
    have safe : Panel.Clear q Z := by
      intro z k pos cap j bad
      obtain ⟨i,hit,_,no⟩ := bad
      have localOk := (Components.Compact.zero.mp (ok z k pos cap)).1
        (j,i) (sample_iff.mpr ⟨Or.inl rfl,hit⟩)
      apply no
      apply Cuts.full_of_cover (F := (TracePlan.required (Varying.positive q z) i (Z z k j false)).leaves)
        (run z k j) hit
      refine ⟨Labeling.wallet_iff_permitted.mpr ?_,fun _ ↦ id,fun _ ↦ id⟩
      intro v on
      rw [← Bool.not_eq_false]
      exact localOk v on
    exact ⟨safe,fun z k pos cap ↦ (eq z k (safe z k pos cap)).mp (ok z k pos cap)⟩
  rintro ⟨clear,ok⟩ z k pos cap
  exact (eq z k (clear z k pos cap)).mpr (ok z k pos cap)

end Pieces

end Rank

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
