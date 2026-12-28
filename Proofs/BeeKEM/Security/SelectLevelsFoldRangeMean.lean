module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRangeHigh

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

open Finset
open Lottery.Retry (mean)

variable {X : Type} {u : Nat}

noncomputable def blend (pos : 0 < u) (W : Fin u → Concentration.Weights X) :
    Concentration.Weights X where
  value p := (∑ j, (W j).value p) / u
  empty := by simp [Concentration.Weights.empty]
  bound p := by
    rw [ENNReal.div_le_iff (by exact_mod_cast pos.ne') (ENNReal.natCast_ne_top _)]
    refine (sum_le_sum fun j _ ↦ (W j).bound p).trans_eq ?_
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm]
  mono e := ENNReal.div_le_div_right (sum_le_sum fun j _ ↦ (W j).mono e) _
  split p r := by
    simp only [← ENNReal.add_div,← sum_add_distrib]
    exact congrArg (· / _) (sum_congr rfl fun j _ ↦ (W j).split p r)

theorem mean_le (pos : 0 < u) (W : Fin u → Concentration.Weights X) (p : X → Prop)
    (F : Fin u → ℝ) (ok : ∀ j, ENNReal.ofReal |F j| ≤ (W j).value p) :
    ENNReal.ofReal |mean F| ≤ (blend pos W).value p := by
  have hu : (0 : ℝ) < u := by exact_mod_cast pos
  rw [mean,abs_div,abs_of_pos hu,ENNReal.ofReal_div_of_pos hu,ENNReal.ofReal_natCast]
  refine ENNReal.div_le_div_right ((ENNReal.ofReal_le_ofReal (abs_sum_le_sum_abs _ _)).trans ?_) _
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _]
  exact sum_le_sum fun j _ ↦ ok j

theorem blend_mono (pos : 0 < u) (W : Fin u → Concentration.Weights X) (p r : X → Prop)
    (sub : ∀ j, (W j).value p ≤ (W j).value r) :
    (blend pos W).value p ≤ (blend pos W).value r :=
  ENNReal.div_le_div_right (sum_le_sum fun j _ ↦ sub j) _

end Many

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
