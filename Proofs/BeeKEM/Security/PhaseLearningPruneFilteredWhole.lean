module

public import Proofs.BeeKEM.Security.PhaseLearningPruneFilteredFamily
public import Proofs.BeeKEM.Security.PhaseCostPruneSamplingLocalScores
public import Proofs.BeeKEM.Security.LotteryCostCoverage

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

theorem target_iff (v : Trace m) (i : Wide.Slot q) :
    Targets (Common.all m) v.log i ↔ Screen.Marked i.val v := by
  simp only [Targets,Common.all,true_and,Screen.Marked]

theorem possible_iff (v : Trace m) (win : Game.Accept k true v) :
    possible q k v = true ↔ Lottery.clear q k v = true := by
  rw [possible,Common.clear_iff_each,Lottery.clear_iff]
  simp only [Screen.Accept,win,true_and,target_iff,Scan.walletClear,Scan.outsideWallet_iff]

theorem event (lim : ∀ u, Game.QueryBound (A u) (q+1))
    (J : Partition (q+1) 1) (d : Seed n 1 (q+1)) (b : Bool) :
    Residual.event (possible q k) G f
      (fun x ↦ stage J k d (A (Derived.tags x))) k b =
    Residual.event (Lottery.clear q k) G f (fun x ↦ A (Derived.tags x)) k b := by
  ext ω
  let R := fun a ↦ (G.derived f).game.run a k (fun _ ↦ b) ω
  let X := A (Derived.tags ω.1)
  have score := (Sampling.Home.whole G f (lim (Derived.tags ω.1)) k J d ω b).score
  change (Game.Accept k true (R (stage J k d X)) ∧
    possible q k (Public.visible (R (stage J k d X))) = false) ↔
    Game.Accept k true (R X) ∧ Lottery.clear q k (Public.visible (R X)) = false
  rw [show Game.Accept k true (R (stage J k d X)) ↔ Game.Accept k true (R X) from score]
  apply and_congr_right
  intro win
  have eq : Public.visible (R (stage J k d X)) = Public.visible (R X) :=
    Sampling.Home.agree_score G f (lim _) k J d ω b win
  rw [eq,← Bool.not_eq_true,← Bool.not_eq_true,possible_iff (q := q) k (Public.visible (R X)) win]

section Family

variable {P : Nat → Suite} {bits m q h : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

theorem whole (J : Phase.Auto.Cuts q (fun _ ↦ 1))
    (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    {A : Derived.Actors P bits m q} (lim : ∀ z a, Game.QueryBound (A z a) (q z+1)) :
    outsideScore J hh K e S f A = Lottery.remaining hh K e S f A := by
  funext z k
  unfold outsideScore outside Residual.rate Lottery.remaining Residual.gap
  simp only [event k _ _ _ (lim z)]
  exact mean_const ((J z).nonempty (bits z)) _

end Family

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered
