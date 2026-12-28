module

public import Proofs.BeeKEM.Security.PhasePrivateWindowSamplerProfilePaired
public import Proofs.BeeKEM.Security.PhasePrivateBinaryExtra
public import Proofs.BeeKEM.Security.PhasePrivateBinaryGap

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

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable (lim : ∀ a j z u, Game.QueryBound (Y a j z u) (q z+1))

include lim

theorem exact_loss :
    Binary.loss (budget s d) (G.plan d hd) hh S f r Y =
      Cap.amount q (fun z k ↦ Profile.average (survival (count s z) (tries d z))
        (Profile.total G hh S f (Y k) z k false)) := by
  funext z k
  let a := clipped q z k
  let Z : Nat → Derived.Actors P bits m q := fun j z ↦
    Y a (Extra.unpack r (budget s d) z j).1.val z
  have agree : ∀ z (j : Fin (count r z)) (v : Fin (count (budget s d) z)),
      Z (Extra.join r (budget s d) z (j,v)).val z = Y a j.val z := by
    intro z j v
    simp only [Z,Extra.unpack_join]
  rw [Binary.loss,Cap.amount,← Profile.combined]
  apply congrArg mean
  funext j
  change mean _ = mean (fun u ↦ survival (count s z) (tries d z)
    (hits (Profile.trials G hh S f (Y a) z a false (j,u))).card)
  rw [← Profile.interchange,← mean_equiv (code s (tries d) z)]
  apply congrArg mean
  funext v
  have eq := Profile.one G d hh S f (Y a) Z hd (lim a) agree z a j v false
  rw [agree] at eq
  exact eq

end Vote

end Sampler

end Proofs.BeeKEM.Security.Live.Phase.Private.Window
