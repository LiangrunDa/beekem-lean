module

public import Proofs.BeeKEM.PPT.Frontier.CensusRoute
public import Proofs.BeeKEM.PPT.Frontier.CensusSum

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select
open Live.Wide.Select.Levels
open Live.Wide.Select.Levels.Online
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Oracle
open Layers (Seat Card card cardEncoding Cell cellEnc)
open Phase.Private (flexPlayer totalFlex)
open Phase.Private.Window

namespace Census

variable {U : Type} {P : Suite} {n r v : Nat}
open Lottery.Retry (mean)
open Classical Finset

namespace Board

variable [DecidableEq U] (B : Board U P n)
    (A : Voters U P n r) (D : Voters U P n v) (E : Transcript U → Prop)

noncomputable def scripts : Finset (Line U) :=
  univ.image fun x : Bool × Fin r ↦ (B.route x.1 (none,∅) 0 (A x.2)).1

theorem mem_scripts (b : Bool) (a : Fin r) :
    (B.route b (none,∅) 0 (A a)).1 ∈ B.scripts A :=
  mem_image.mpr ⟨(b,a),mem_univ _,rfl⟩

noncomputable def freq (b : Bool) (l : Line U) : ℝ := B.votes A b l / (r : ℝ)

noncomputable def avg (b : Bool) :=
  mean fun a ↦ if E (B.play b (A a)) then (1 : ℝ) else 0

theorem avg_le (b : Bool) : B.avg A E b ≤ 1 := by
  by_cases pos : 0 < r
  · refine le_trans ?_ (Lottery.Retry.mean_const pos 1).le
    unfold avg mean
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg r)
    apply sum_le_sum
    intro i _
    split <;> simp
  have eq := Nat.eq_zero_of_not_pos pos
  subst r
  simp [avg,mean]

theorem freq_sum (L : Finset (Line U)) (yes : ∀ t, E t → t.guess = true)
    (cover : B.scripts A ⊆ L) (b : Bool) :
    (∑ l ∈ L.filter (fun l ↦ E (B.finish (none,∅) l)), B.freq A b l) = B.avg A E b := by
  let X := fun i ↦ B.route b (none,∅) 0 (A i)
  let F := fun l ↦ E (B.finish (none,∅) l)
  have step (l : Line U) :
      B.votes A b l = (univ.filter fun i ↦ X i = (l,true)).card := by
    unfold votes Paths.count
    apply congrArg Finset.card
    apply filter_congr
    exact fun i _ ↦ (B.route_iff b (none,∅) 0 (A i) l true).symm
  simp only [freq,← Finset.sum_div,← Nat.cast_sum,step]
  rw [fiber_sum X F L (fun i _ _ ↦ cover (B.mem_scripts A b i))]
  unfold avg mean
  congr 1
  rw [← sum_filter]
  have eq : (univ.filter fun j ↦ (X j).2 = true ∧ F (X j).1) =
      univ.filter fun j ↦ E (B.play b (A j)) :=
    filter_congr fun j _ ↦ (B.win_iff b (A j) E yes).symm
  rw [eq,sum_const,nsmul_eq_mul,mul_one]

end Board

end Census

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
