module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPoolCut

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

theorem all_limits (P : Nat → Nat → Nat → Prop)
    (each : ∀ L : Limits, ∃ N, ∀ z ≥ N, ∀ k, P z k (L z k)) :
    ∃ N, ∀ z ≥ N, ∀ k l, P z k l := by
  classical
  have pick (z k : Nat) : ∃ l, P z k l → ∀ j, P z k j := by
    by_cases h : ∀ j, P z k j
    · exact ⟨0,fun _ ↦ h⟩
    obtain ⟨l,bad⟩ := not_forall.mp h
    exact ⟨l,fun yes ↦ (bad yes).elim⟩
  choose L best using pick
  obtain ⟨N,ok⟩ := each L
  exact ⟨N,fun z late k ↦ best z k (ok z late k)⟩

def constant (l : Nat) : Limits := fun _ _ ↦ l

def Uniform (g : Score m) (q R : Nat → Nat) (ε : Nat → ℝ≥0∞) :=
  ∀ (d : Target.Selectors m q) (G : Grouping m q) (F : Spot.Test m q),
    ∃ N, ∀ z ≥ N, ∀ k l, 1 ≤ k → k ≤ q z+2 → l ≤ z^(R z) →
      ENNReal.ofReal |variation d (inside F (constant l)) G g z k| ≤ ε z

theorem Bound.uniform (ok : Bound g q R ε) (pm : PolyBound m) (pq : PolyBound q) :
    Uniform g q R ε := by
  intro d G F
  refine all_limits (fun z k l ↦ 1 ≤ k → k ≤ q z+2 → l ≤ z^(R z) →
    ENNReal.ofReal |variation d (inside F (constant l)) G g z k| ≤ ε z) ?_
  intro L
  obtain ⟨N,le⟩ := ok d G (cut F L pm pq)
  rw [cut_event] at le
  refine ⟨N,fun z late k pos cap low ↦ ?_⟩
  exact le z late k pos cap (cut_pays F L pm pq low)

variable (d : Target.Selectors m q) (G : Grouping m q) (F : Spot.Test m q) (L : Limits)

noncomputable def distance (g : Score m) : Amount := fun z k ↦
  ∑ j, |component d (FinalTests.event F) G g z k j - component d (rest F L) G g z k j|

theorem distance_eq (add : Additive (g z k)) :
    distance d G F L g z k = variation d (inside F L) G g z k := by
  unfold distance variation
  exact Finset.sum_congr rfl fun j _ ↦ by rw [part F L d G add j,add_sub_cancel_right]

theorem Uniform.compare (bound : Uniform g q R ε) (add : ∀ z k, Additive (g z k)) :
    ∃ N, ∀ z ≥ N, ∀ k, 1 ≤ k → k ≤ q z+2 → ∀ L : Limits, L z k ≤ z^(R z) →
      ENNReal.ofReal |distance d G F L g z k| ≤ ε z ∧
      ENNReal.ofReal |variation d (FinalTests.event F) G g z k -
        variation d (rest F L) G g z k| ≤ ε z := by
  obtain ⟨N,le⟩ := bound d G F
  refine ⟨N,fun z late k pos cap L low ↦ ?_⟩
  have h : ENNReal.ofReal |variation d (inside F L) G g z k| ≤ ε z :=
    le z late k _ pos cap low
  rw [distance_eq d G F L (add z k)]
  exact ⟨h,(ENNReal.ofReal_le_ofReal (change F L d G (add z k))).trans h⟩

end Groups

end UniformTests

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
