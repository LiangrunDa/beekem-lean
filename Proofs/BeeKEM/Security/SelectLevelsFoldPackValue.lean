module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPackCount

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

variable {m q n : Nat} {i : Slot q} {p r : Storage.Branch.Event m}
    {U : Finset (User m)} {G : Storage.Branch.Event m → ℝ} {δ : ℝ}
    {X : (Fin d → Bool) → Pick m q n}

noncomputable def value (k : Nat) (G : Storage.Branch.Event m → ℝ) (v : Bool)
    (X : Label d → Pick m q n) : ℝ :=
  max 0 (univ.inf' univ_nonempty fun l ↦ Storage.Branch.Cells.oriented v G ((X l).scored k))

theorem nn : 0 ≤ value k G sgn X := le_max_left _ _

theorem le_abs (l : Label d) : value k G sgn X ≤ |G ((X l).scored k)| := by
  refine max_le (abs_nonneg _) (le_trans (Finset.inf'_le _ (mem_univ l)) ?_)
  cases sgn
  · exact neg_le_abs _
  · exact le_abs_self _

theorem lt_value (nonneg : 0 ≤ δ) :
    δ < value k G sgn X ↔ ∀ l, δ < Storage.Branch.Cells.oriented sgn G ((X l).scored k) := by
  simp only [value,lt_max_iff,not_lt_of_ge nonneg,false_or,Finset.lt_inf'_iff,mem_univ,true_implies]

theorem Group.total (h : Group U k i p X) (add : Additive G) (v : Bool) :
    (2:ℝ)^d * value k G v X ≤
      max 0 (Storage.Branch.Cells.oriented v G (fun t ↦ ∃ l, (X l).scored k t)) := by
  rw [h.sum add v,value,mul_max_of_nonneg _ _ (by positivity),mul_zero]
  refine max_le_max le_rfl ?_
  let f (l : Label d) := Storage.Branch.Cells.oriented v G ((X l).scored k)
  calc
    _ = ∑ _l : Label d, univ.inf' univ_nonempty f := by
      simp only [f,Finset.sum_const,Finset.card_univ,count,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
    _ ≤ _ := Finset.sum_le_sum fun _ hl ↦ Finset.inf'_le f hl

end Pack

end Leaf

end Signed

end Trees

end Many

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
