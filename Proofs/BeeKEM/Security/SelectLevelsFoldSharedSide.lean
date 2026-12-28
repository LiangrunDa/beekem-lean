module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSharedBound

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

namespace Pack

open Storage.Branch (literal focus nonempty)
open Finset (univ mem_univ univ_nonempty)

namespace Column

open Isolated (near far)
open Cutoff (vote)

namespace Shared

open Storage.Branch.Cells (initial)
open Pinned (Schedule)
variable {H : Exempt m} {X : Trial m q N d} {E : Library m q} {v : Test m q}

variable {I : Location q} {J : Regions m d} {V : Label d → Law m}

variable {c : Target.Selectors m q}

open Storage.Branch.Cells.Local (nodes leaves)
variable {w : Nat → Bool}

noncomputable def sign (x : ℝ) : Bool := decide (0 ≤ x)

def towards (v : Bool) (x : ℝ) := if v then x else -x

theorem one_side {x y : ℝ} {c : ℝ≥0∞} (h : ENNReal.ofReal |x-y| ≤ c) :
    ENNReal.ofReal |x| ≤ c + ENNReal.ofReal (towards (sign x) y) := by
  refine le_trans ?_ (add_le_add h le_rfl)
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (ENNReal.ofReal_add_le ..)
  simp only [sign,towards,decide_eq_true_eq]
  split_ifs with hx
  · rw [abs_of_nonneg hx]
    exact (sub_le_iff_le_add).mp (le_abs_self _)
  rw [abs_of_neg (lt_of_not_ge hx)]
  have le := neg_le_abs (x-y)
  linarith

theorem finish {x : Amount} (cap : ∀ z k, x z k = x z (clipped q z k))
    (each : ∀ (s : Schedule q) (a : Nat), ∃ y : Amount,
      Residual.Close x (fun z k ↦ y z (clipped q z k)) ∧
      ∃ l : Nat, ∀ z ≥ l, (z : ℝ≥0∞)^a *
        ENNReal.ofReal (towards (sign (x z (s.win z))) (y z (s.win z))) ≤ 1) :
    UniformSmall (magnitude x) := by
  refine UniformSmall.iff_schedules.mpr fun w pos a ↦ ?_
  obtain ⟨y,near,l,low⟩ := each (.of q w pos) (a+1)
  let t := fun z ↦ y z (clipped q z (w z))
  have one : Accuracy (a+1) (fun z _ ↦ ENNReal.ofReal |x z (w z) - t z|) := by
    obtain ⟨j,good⟩ := near.schedule w pos (a+1)
    exact ⟨j,fun z hz _ _ ↦ good z hz⟩
  have two : Accuracy (a+1)
      (fun z _ ↦ ENNReal.ofReal (towards (sign (x z (w z))) (t z))) := by
    refine ⟨l,fun z hz _ _ ↦ ?_⟩
    dsimp only
    rw [cap z (w z)]
    exact low z hz
  obtain ⟨j,total⟩ := one.add two
  refine ⟨j,fun z hz ↦ le_trans (mul_le_mul_right ?_ _) (total z hz 1 le_rfl)⟩
  exact one_side (x := x z (w z)) (y := t z) le_rfl

end Shared

end Column

end Pack

end Leaf

end Signed

end Trees

end Many

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
