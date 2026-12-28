module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPoolLimits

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

open Native.Pricing (Board)
open CountTests (Boards)

namespace Groups

variable {g : Score m} {R : Nat → Nat} {ε : Nat → ℝ≥0∞}

def Comparison (g : Score m) (q R : Nat → Nat) (ε : Nat → ℝ≥0∞) :=
  ∀ (d : Target.Selectors m q) (G : Grouping m q) (F : Spot.Test m q),
    ∃ N, ∀ z ≥ N, ∀ k, 1 ≤ k → k ≤ q z+2 → ∀ L : Limits, L z k ≤ z^(R z) →
      ENNReal.ofReal |distance d G F L g z k| ≤ ε z ∧
      ENNReal.ofReal |variation d (FinalTests.event F) G g z k -
        variation d (rest F L) G g z k| ≤ ε z

def Simultaneous (g : Score m) (q : Nat → Nat) :=
  ∃ R, Growing R ∧ ∃ ε, Negligible ε ∧ Comparison g q R ε

theorem simultaneous (pm : PolyBound m) (pq : PolyBound q)
    (all : Common g q) (add : ∀ z k, Additive (g z k)) : Simultaneous g q := by
  obtain ⟨R,grow,ε,small,low⟩ := groups g all add
  exact ⟨R,grow,ε,small,fun d G F ↦ (low.uniform pm pq).compare d G F add⟩

def Within (q R : Nat → Nat) (L : Limits) :=
  ∃ N, ∀ z ≥ N, ∀ k, 1 ≤ k → k ≤ q z+2 → L z k ≤ z^(R z)

theorem bounded {L : Limits} {B : Nat → Nat} (grow : Growing R) (pB : PolyBound B)
    (le : ∀ z k, 1 ≤ k → k ≤ q z+2 → L z k ≤ B z) :
    Within q R L := by
  obtain ⟨a,N,low⟩ := pB
  obtain ⟨M,high⟩ := grow.2.2 a
  refine ⟨max 1 (max N M),?_⟩
  intro z late k pos cap
  obtain ⟨one,rest⟩ := max_le_iff.mp late
  obtain ⟨n,u⟩ := max_le_iff.mp rest
  exact (le z k pos cap).trans ((low z n).trans (Nat.pow_le_pow_right one (high z u)))

theorem eventually_small {p : Amount} (small : Negligible ε)
    (low : ∃ N, ∀ z ≥ N, ∀ k, 1 ≤ k → k ≤ q z+2 → ENNReal.ofReal |p z k| ≤ ε z) :
    WindowSmall q p := by
  apply (window_iff q p).mp
  apply UniformSmall.iff_accuracy.mpr
  intro a
  obtain ⟨N,le⟩ := low
  obtain ⟨M,fee⟩ := small a
  refine ⟨max N M,?_⟩
  intro z late k pos
  obtain ⟨n,u⟩ := max_le_iff.mp late
  exact (mul_le_mul_right (le z n _ (clipped_pos q z pos) (clipped_le q z k)) _).trans (fee z u)

variable (d : Target.Selectors m q) (G : Grouping m q) (F : Spot.Test m q) {L : Limits}

theorem Comparison.distance_small (ok : Comparison g q R ε) (small : Negligible ε)
    (low : Within q R L) : WindowSmall q (distance d G F L g) := by
  obtain ⟨N,le⟩ := ok d G F
  obtain ⟨M,cut⟩ := low
  refine eventually_small small ⟨max N M,fun z late k pos cap ↦ ?_⟩
  obtain ⟨n,u⟩ := max_le_iff.mp late
  exact (le z n k pos cap L (cut z u k pos cap)).1

theorem Comparison.iff_rest (ok : Comparison g q R ε) (small : Negligible ε)
    (low : Within q R L) :
    WindowSmall q (variation d (FinalTests.event F) G g) ↔
      WindowSmall q (variation d (rest F L) G g) := by
  rw [← window_iff,← window_iff]
  apply Residual.Close.iff_small
  obtain ⟨N,le⟩ := ok d G F
  obtain ⟨M,cut⟩ := low
  refine (window_iff q (fun z k ↦ variation d (FinalTests.event F) G g z k -
    variation d (rest F L) G g z k)).mpr (eventually_small small ⟨max N M,?_⟩)
  intro z late k pos cap
  obtain ⟨n,u⟩ := max_le_iff.mp late
  exact (le z n k pos cap L (cut z u k pos cap)).2

end Groups

end UniformTests

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
