module

public import Proofs.BeeKEM.Security.PhasePrivateWindowSamplerVoteSide

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Private.Window

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Meter (Actor)
open Oracle
open Learning Learning.BatchFit Learning.BatchFit.Prune
open Sampling (Setup)
open Learning.BatchFit.Prune.Filtered.VCD.Input
open Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Meter
  (seeds steps plainTrace derivedTrace mode)

variable {P : Nat → Suite} {bits m q h r s L W N : Nat → Nat} {σ : Nat → Type}
open Pack (Feature Online)
open Cost (Tick)
open Lottery.Retry (mean mean_const)
open Residual (Amount magnitude)
open RandomBits (clipped)

open Pack.Meter (Routine)

namespace Sampler

variable (G : Sampler m q r s L W) (d : Nat → Nat)
    (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (X : Nat → Derived.Actors P bits m q) (Y : Training.Panel.Players P bits m q)
    (A : Original P bits m σ r) (T : Tagged P bits m q σ r)

namespace Vote

open Lottery.Retry (hits mean_diff)
open Counting (Tickets)
open scoped ENNReal

variable (hd : ∀ z, 0 < d z)

open Profile (survival)
variable (b : Bool)

theorem risk (ok : Matches X Y b) (hd : ∀ z, 0 < d z) (z k : Nat)
    (u : Tickets S m q h r z) (no : Counting.flag hh S f X (bad G d b) z k u = false) :
    survival (count s z) (tries d z) (Profile.total G hh S f (Y k) z k false u) ≤ 1/(2:ℝ)^(z+1) := by
  have hit := dense G d b z k u.1 (Ordinary.table S hh f (X u.1.val) z k u.2 false) (hd z) no
  have high : Profile.limit (count s z) (d z) ≤ Profile.total G hh S f (Y k) z k false u := by
    rw [← not_lt,Profile.lt_limit (Private.positive s z) (hd z),not_lt]
    unfold Profile.total Profile.trials
    rw [table hh S f X Y b ok]
    exact hit
  exact (Profile.anti _ _ high).trans (Profile.small (Private.positive s z) (hd z) _)

theorem loss_le (ok : Matches X Y b) (hd : ∀ z, 0 < d z) (z k : Nat) :
    let T := Profile.total G hh S f (Y k) z k false
    Profile.average (survival (count s z) (tries d z)) T ≤
      Tally.portion (Counting.flag hh S f X (bad G d b) z k) + 1/(2:ℝ)^(z+1) := by
  intro T
  let p := Counting.flag hh S f X (bad G d b) z k
  have pos := Counting.positive S m q h r z
  let e := 1/(2:ℝ)^(z+1)
  have point (u : Tickets S m q h r z) :
      survival (count s z) (tries d z) (T u) ≤ (if p u then 1 else 0) + e := by
    split
    · have le := Profile.anti (count s z) (tries d z) (Nat.zero_le (T u))
      rw [Profile.survival_zero (Private.positive s z)] at le
      exact le.trans (le_add_of_nonneg_right (by unfold e; positivity))
    next fail =>
      rw [zero_add]
      exact risk G d hh S f X Y b ok hd z k u (Bool.eq_false_iff.mpr fail)
  have sum := Finset.sum_le_sum (s := Finset.univ) fun u _ ↦ point u
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at sum
  rw [Profile.average,Tally.portion,Tally.yes,Finset.natCast_card_filter]
  apply (div_le_div_of_nonneg_right sum (by positivity)).trans
  rw [add_div,mul_div_cancel_left₀ _ (by positivity)]

end Vote

end Sampler

end Proofs.BeeKEM.Security.Live.Phase.Private.Window
