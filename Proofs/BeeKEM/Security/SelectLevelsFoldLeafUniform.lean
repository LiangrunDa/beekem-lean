module

public import Proofs.BeeKEM.Security.SelectLevelsFoldLeafTiny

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

namespace Many

open Storage.Many (Safe Fixed All)
open Phase.Private.Window
variable {D : Library m q} {s : Schedule q}
    {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}
    {z k : Nat}

open Storage (defects)
open Limit (Near)

variable {t : Transcript (User (m z))} {i : Slot (q z)} {b : Nat}

namespace Trees

open Storage.Branch (Request Word Fork)
open Attention (Law)
variable {p : PublicEvent m} {u : Test m q} {W : Law m} {R d : Nat}

namespace Signed

open Storage.Branch.Cells (Positive oriented)
variable {F : Score m} {sgn : Bool} {τ : Nat → Nat → ℝ}

namespace Leaf

variable {N : Nat → Nat}

variable {a l : Nat}

theorem le_threshold {x : ℝ} (pos : 1 ≤ z)
    (small : (z : ℝ≥0∞)^a * ENNReal.ofReal |x| ≤ 1) : |x| ≤ threshold a z k := by
  have hp : (z : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show z ≠ 0 by omega)
  have bound : ENNReal.ofReal |x| ≤ floorAt a z k := by
    rw [floorAt,← one_div]
    apply (ENNReal.le_div_iff_mul_le (.inr one_ne_zero) (.inr ENNReal.one_ne_top)).mpr
    rwa [mul_comm]
  rw [threshold,← ENNReal.toReal_ofReal (abs_nonneg x)]
  exact ENNReal.toReal_mono (ENNReal.inv_ne_top.mpr (pow_ne_zero _ hp)) bound

theorem Tiny.uniform (small : Tiny F q N) (a : Nat) :
    ∃ l : Nat, ∀ z ≥ l, ∀ k, 1 ≤ k → k ≤ q z+2 → ∀ B : Pick (m z) (q z) (N z),
      |F z k (B.scored k)| ≤ threshold a z k := by
  let bad (z : Nat) := ∃ k, 1 ≤ k ∧ k ≤ q z+2 ∧ ∃ B : Pick (m z) (q z) (N z),
    threshold a z k < |F z k (B.scored k)|
  have each (z : Nat) : ∃ k, 1 ≤ k ∧ k ≤ q z+2 ∧ ∃ B : Pick (m z) (q z) (N z),
      bad z → threshold a z k < |F z k (B.scored k)| := by
    by_cases h : bad z
    · obtain ⟨k,pos,cap,B,yes⟩ := h
      exact ⟨k,pos,cap,B,fun _ ↦ yes⟩
    exact ⟨1,le_rfl,by omega,default,fun yes ↦ (h yes).elim⟩
  choose w pos cap B large using each
  obtain ⟨l,low⟩ := small ⟨w,pos,cap⟩ B a
  refine ⟨max 1 l,fun z hz k hk le X ↦ le_of_not_gt fun h ↦ ?_⟩
  exact (large z ⟨k,hk,le,X,h⟩).not_ge (le_threshold (by omega) (low z (by omega)))

end Leaf

end Signed

end Trees

end Many

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
