module

public import Proofs.BeeKEM.Security.PhaseLearningPruneFilteredWhole
public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredFamily
public import Proofs.BeeKEM.Security.PhaseLearningPruneTallyPaired

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Lottery.Retry (mean mean_const hits misses failed)

open Pack (Profile Feature Online)
open HeldOut (Trace)
open Pack.Keyed (Policy)
variable {P : Suite} {m q h n B W w t k : Nat}
variable (k : Nat) (G : Data (User m) (Draw P m q h) P n)
    (f : Transform (Draw P m q h) n) (A : Derived.Tagged P n m q)

def missed (q k : Nat) (v : Trace m) := verdict k v && !possible q k v

theorem missed_iff (q k : Nat) (v : Trace m) :
    missed q k v = true ↔ Residual.outside (Lottery.clear q k) k v := by
  have win : verdict k v = true ↔ Game.Accept k true v := by
    simp only [Game.Accept,verdict,Bool.and_eq_true,Cost.check_iff]
  rw [missed,Bool.and_eq_true,win,Residual.outside,Bool.not_eq_true']
  apply and_congr_right
  intro h
  rw [← Bool.not_eq_true,← Bool.not_eq_true,possible_iff k v h]

def ballot (X : Fin w → Draw P m q h) (b : Bool) (i : Seed n w (q+1)) :=
  missed q k (Joint.run k G f A (sample X i) b)

theorem ballot_cap (X : Fin w → Draw P m q h) (lim : ∀ u, Game.QueryBound (A u) (q+1)) :
    ballot k G f A X = ballot (cap (q+1) k) G f A X := by
  funext b i
  let ω := sample (Q := q+1) X i
  have same : Joint.run k G f A ω b = Joint.run (cap (q+1) k) G f A ω b := by
    unfold Joint.run
    rw [(capped G f (lim _)).same]
  have len : (Joint.run k G f A ω b).log.length ≤ q+1 :=
    (lim (Derived.tags ω.1)).length (G.derived f).game k (fun _ ↦ b) ω
  change missed q k (Joint.run k G f A ω b) = missed q _ (Joint.run (cap (q+1) k) G f A ω b)
  rw [← same,missed,missed,Cap.verdict_eq k len,Filtered.Meter.possible_eq q k len]

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
    [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]
    {S : Sources P Unit} {X : Fin w → Draw P m q h}

theorem rate_eq (src : MeasurePreserving X (Lottery.AddressSampler.finite (Fin w)) (draws S m q h))
    (lim : ∀ u, Game.QueryBound (A u) (q+1)) (b : Bool) :
    Residual.rate (Lottery.clear q k) G f (fun x ↦ A (Derived.tags x)) k (draws S m q h) b =
      Tally.portion (ballot k G f A X b) := by
  let E : Set (Joint.Pair m) := {y | missed q k (y b) = true}
  have eq : Residual.event (Lottery.clear q k) G f (fun x ↦ A (Derived.tags x)) k b =
      Joint.run k G f A ⁻¹' E := by
    ext ω
    exact (missed_iff q k (Joint.run k G f A ω b)).symm
  rw [Residual.rate,eq,Joint.joint_law k G f A src lim E]
  unfold Tally.portion
  rw [Fintype.card_fin]
  exact Learning.rate_eq _

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered
