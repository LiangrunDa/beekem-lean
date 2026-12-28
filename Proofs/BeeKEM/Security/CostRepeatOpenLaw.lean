module

public import Proofs.BeeKEM.Security.CostRepeatOpenProgram

@[expose] public section

namespace Proofs.BeeKEM.Security.Cost.Repeat.Open

open MeasureTheory Live IdealSecret Batch.Path
open _root_.Proofs.BeeKEM.Security.Live.Repeated

variable {P : Suite} {n q : Nat} [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
    (S : Sources P Unit) (e : P.SK ↪ Bits n) (fill : P.SK)
    (A : Game.Player Bool (Pair.Response P n)) (k : Nat) (active : Active q)

noncomputable def probH (b : Bool) : ℝ :=
  (coins S n q).real {x | (runHK e fill A k active b x).value = true}

noncomputable def probE (b : Bool) : ℝ :=
  (coins S n q).real {x | (runSE e fill A k active b x).value = true}

noncomputable def probOut (b : Bool) : ℝ :=
  (publicCoins S e q b).real {x | (runOutput e fill A k active x).value = true}

theorem output_branch (i : Slot q) (u b : Bool) :
    Path.publicLaw ((source S q).withPrefix n (i.val+1))
        (permittedPrograms e fill A k active i u).delivery (width i) b =
      terminalLaw S e b i := by
  unfold permittedPrograms
  split <;> rfl

variable [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]

theorem hk_law (b : Bool) :
    probH S e fill A k active b = average (hk S (permittedPrograms e fill A k active)) b := by
  apply mix_average (fun (i : Slot q) _ ↦ branchLaw S n i) (runHK e fill A k active)
  intro i u
  exact Path.hkr_law (viewer e fill A k active i u)
    ((source S q).withPrefix n (i.val+1)) (width i) b

theorem se_law (b : Bool) :
    probE S e fill A k active b = average (se S (permittedPrograms e fill A k active)) b := by
  apply mix_average (fun (i : Slot q) _ ↦ branchLaw S n i) (runSE e fill A k active)
  intro i u
  exact Path.cpa_law (viewer e fill A k active i u)
    ((source S q).withPrefix n (i.val+1)) (width i) b

theorem output_law (b : Bool) :
    probOut S e fill A k active b = average (out S (permittedPrograms e fill A k active)) b := by
  apply mix_average (fun (i : Slot q) _ ↦ terminalLaw S e b i)
    (fun _ ↦ runOutput e fill A k active)
  intro i u
  rw [← output_branch S e fill A k active i u b]
  exact Path.output_law ((source S q).withPrefix n (i.val+1)) (viewer e fill A k active i u)
    (width i) b

theorem expense_eq :
    expense (probH S e fill A k active) (probE S e fill A k active) (probOut S e fill A k active) =
      cost S (permittedPrograms e fill A k active) := by
  simp only [cost, expense, diff, hk_law, se_law, output_law]

variable {K : Keys P} {S e A k active}

theorem identity (v : Two.Consistent S K) (queries : Game.QueryBound A (q+1))
    (scope : ∀ᵐ x ∂draws S q, Covered K e k A active x) :
    (generate q K e).controller.source.game.ki (SingleChallenge.law (draws S q) (uniform n)) A k =
      |2 * ((q+1 : Nat) : ℝ) *
        (4 * (diff (probH S e fill A k active) + diff (probE S e fill A k active)) +
          diff (probOut S e fill A k active))| := by
  rw [Repeated.identity v (open_realizes v fill scope) queries]
  simp only [diff, hk_law, se_law, output_law]

theorem bound (v : Two.Consistent S K) (queries : Game.QueryBound A (q+1))
    (scope : ∀ᵐ x ∂draws S q, Covered K e k A active x) :
    (generate q K e).controller.source.game.ki (SingleChallenge.law (draws S q) (uniform n)) A k ≤
      2 * ((q+1 : Nat) : ℝ) *
        expense (probH S e fill A k active) (probE S e fill A k active)
          (probOut S e fill A k active) := by
  rw [expense_eq]
  exact open_bound v fill queries scope

end Proofs.BeeKEM.Security.Cost.Repeat.Open
