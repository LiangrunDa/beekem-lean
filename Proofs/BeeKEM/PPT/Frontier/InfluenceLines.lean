module

public import Proofs.BeeKEM.PPT.Frontier.InfluenceBase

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

namespace Influence

open Census (Board Voters Line)
open Finset Classical
open Polar (delta)

variable {U : Type} {P : Suite} {n r : Nat} [DecidableEq U]
variable (B : Board U P n) (A : Voters U P n r) (fill : P.SK)
    (R : Finset Nat) (E : Finset Nat → Transcript U → Prop)

noncomputable def cost (W J : Finset Nat) : ℝ :=
  diff fun b ↦ B.avg (chosen fill B.window A J) (E W) b

noncomputable def fee (l : Line U) : ℝ :=
  ∑ W ∈ R.powerset, if E W (B.finish (none,∅) l)
    then delta (margin B A fill l) W else 0

theorem includes {J : Finset Nat} (sub : J ⊆ R) :
    B.scripts (chosen fill B.window A J) ⊆ lines B A fill R :=
  fun _ h ↦ mem_biUnion.mpr ⟨J,mem_powerset.mpr sub,h⟩

theorem cost_sum (hit : ∀ W t, E W t → t.guess = true)
    (W J : Finset Nat) (sub : J ⊆ R) :
    cost B A fill E W J =
      ∑ l ∈ (lines B A fill R).filter (fun l ↦ E W (B.finish (none,∅) l)),
        margin B A fill l J := by
  have eq := B.freq_sum (chosen fill B.window A J) (E W) (lines B A fill R)
    (hit W) (includes B A fill R sub)
  simp only [cost,margin,diff,← eq,sum_sub_distrib]

theorem cost_delta (hit : ∀ W t, E W t → t.guess = true)
    (W : Finset Nat) (sub : W ⊆ R) :
    delta (cost B A fill E W) W =
      ∑ l ∈ lines B A fill R, if E W (B.finish (none,∅) l) then
        delta (margin B A fill l) W else 0 := by
  rw [← sum_filter]
  unfold delta
  rw [sum_comm (s := filter _ _)]
  refine sum_congr rfl fun J mem ↦ ?_
  rw [cost_sum B A fill R E hit W J ((mem_powerset.mp mem).trans sub),mul_sum]

theorem by_line (hit : ∀ W t, E W t → t.guess = true) :
    (∑ W ∈ R.powerset, delta (cost B A fill E W) W) =
    ∑ l ∈ lines B A fill R, fee B A fill R E l := by
  unfold fee
  rw [sum_comm (s := lines B A fill R)]
  exact sum_congr rfl fun W mem ↦ cost_delta B A fill R E hit W (mem_powerset.mp mem)

end Influence

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
