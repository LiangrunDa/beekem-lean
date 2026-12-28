module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRangePrice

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

namespace Price

open ByRequest.Static.Shape (Counts bill encode)
open Finset
variable {g : Score m} {j l : Nat}

theorem card_possible (m q : Nat) : (possible m q).card ≤ Cuts.boardFee m q + 1 := by
  have size : (univ : Finset (Counts m q)).card = Cuts.boardFee m q := by
    rw [card_univ,Fintype.card_congr (encode m q),Fintype.card_fin]
  exact (card_insert_le ..).trans (Nat.succ_le_succ (card_image_le.trans_eq size))

theorem size_poly (pm : PolyBound m) (pq : PolyBound q) :
    PolyBound (fun z ↦ Cuts.boardFee (m z) (q z) + 1) :=
  let a := pm.add (PolyBound.const 2)
  let b := pq.add (PolyBound.const 2)
  (((a.mul a).mul b).mul b).add (PolyBound.const 1)

theorem cumulative (add : Additive (g z k)) (l : Nat) :
    g z k (under q z k (l+1)) = g z k (exactFee q z k (l+1)) + g z k (under q z k l) := by
  rw [← add.2 _ _ (fun _ yes no ↦ (step.mp no).2 yes)]
  congr 1
  funext t
  by_cases h : under q z k l t
  · exact propext (iff_of_true (mono (Nat.le_succ l) h) (.inr h))
  exact propext (by simp only [step,h,not_false_eq_true,and_true,or_false])

theorem exact_bound {ε : ℝ≥0∞} (add : Additive (g z k))
    (bound : ∀ j ≤ l, ENNReal.ofReal |g z k (under q z k j)| ≤ ε) (le : j ≤ l) :
    ENNReal.ofReal |g z k (exactFee q z k j)| ≤ ε + ε := by
  cases j with
  | zero =>
    have eq : (exactFee q z k 0 (n := m z)) = under q z k 0 :=
      funext fun _ ↦ propext zero
    rw [eq]
    exact (bound 0 le).trans (le_add_right le_rfl)
  | succ j =>
    rw [eq_sub_of_add_eq (cumulative (q := q) add j).symm]
    refine le_trans ?_ (add_le_add (bound (j+1) le) (bound j ((Nat.le_succ _).trans le)))
    rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (abs_sub _ _)

noncomputable def variationAt (g : Score m) (q : Nat → Nat) (z k l : Nat) :=
  ∑ j ∈ (possible (m z) (q z)).filter (· ≤ l), ENNReal.ofReal |g z k (exactFee q z k j)|

theorem variation_bound {ε : ℝ≥0∞} (add : Additive (g z k))
    (bound : ∀ j ≤ l, ENNReal.ofReal |g z k (under q z k j)| ≤ ε) :
    variationAt g q z k l ≤ (↑(Cuts.boardFee (m z) (q z) + 1) : ℝ≥0∞) * (ε + ε) := by
  unfold variationAt
  refine (sum_le_sum (fun j hj ↦ exact_bound add bound (mem_filter.mp hj).2)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_left (Nat.cast_le.mpr ((card_filter_le ..).trans (card_possible _ _))) _

end Price

end UniformTests

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
