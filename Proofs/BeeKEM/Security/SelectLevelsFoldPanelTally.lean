module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPanelReduce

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

variable {J : Nat → Type} {Z : ∀ z, Nat → J z → Pair (m z)}
    {W : Attention.Law m} {A₀ : PublicEvent m}

variable [∀ z, Fintype (J z)]

variable (exactRows : ∀ z k, Exact (bits z) (Z z k) (W z k) (g z k))
    (add : ∀ z k, Additive (g z k)) (run : Realized q Z)
    (cards : ∀ z, 0 < Fintype.card (J z))

def Balanced (q : Nat → Nat) (Z : ∀ z, Nat → J z → Pair (m z)) : Prop :=
  Tally.FiniteBalance q fun z k ↦ mark (Z z k) (Typical.Balance.conflict m q z k)

include exactRows cards in
theorem numbers (E : PublicEvent m) :
    WindowSmall q (fun z k ↦ g z k (E z k)) ↔
      Tally.FiniteBalance q fun z k ↦ mark (Z z k) (E z k) := by
  rw [← window_iff,UniformSmall.iff_accuracy]
  simp only [Accuracy,magnitude,fun z k ↦ (exactRows z k).signed,Tally.numeric _ (cards _)]
  constructor
  · intro low d
    obtain ⟨l,le⟩ := low d
    refine ⟨l,fun z hz k pos cap ↦ ?_⟩
    have eq : clipped q z k = k := min_eq_left cap
    simpa only [eq] using le z hz k pos
  intro low d
  obtain ⟨l,le⟩ := low d
  exact ⟨l,fun z hz k pos ↦ le z hz _ (clipped_pos q z pos) (clipped_le q z k)⟩

include exactRows add run cards in
theorem criterion (pm : PolyBound m) (pq : PolyBound q) (low : Sparse q Z) (ok : Uniform g q) :
    WindowSmall q (total g) ↔ Balanced q Z :=
  (reduce exactRows add run cards pm pq low ok).trans
    (numbers (q := q) exactRows cards (Typical.Balance.conflict m q))

omit [∀ z, Fintype (J z)] in
def Clear (q : Nat → Nat) (Z : ∀ z, Nat → J z → Pair (m z)) :=
  ∀ z k, 1 ≤ k → k ≤ q z+2 → ∀ j, ¬ Typical.Balance.conflict m q z k (Z z k j false)

theorem Clear.balanced (lift : ∀ z k i b, ∃ j, Z z k j false = Z z k i b)
    (ok : Clear q Z) : Balanced q Z := by
  refine fun d ↦ ⟨0,fun z _ k pos cap ↦ ?_⟩
  have none (b : Bool) : yes (mark (Z z k) (Typical.Balance.conflict m q z k) b) = ∅ := by
    ext i
    obtain ⟨j,eq⟩ := lift z k i b
    simp only [yes,mem_filter,mem_univ,true_and,marked,← eq,notMem_empty,iff_false]
    exact ok z k pos cap j
  simp [Tally.distance,none]

end Panel

end Census

end Choice

end Local

end Certificates

end UniformTests

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
