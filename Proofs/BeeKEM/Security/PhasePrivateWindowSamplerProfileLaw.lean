module

public import Proofs.BeeKEM.Security.PhasePrivateWindowSamplerProfileCount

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
    (X Y : Nat → Derived.Actors P bits m q)
    (A : Original P bits m σ r) (T : Tagged P bits m q σ r)

namespace Profile

open Lottery.Retry (hits mean_diff)
open Counting (Tickets)
open scoped ENNReal

variable (hd : ∀ z, 0 < d z)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable (lim : ∀ j z u, Game.QueryBound (X j z u) (q z+1))
    (agree : ∀ z (j : Fin (count r z)) (v : Fin (count (budget s d) z)),
      Y (Extra.join r (budget s d) z (j,v)).val z = X j.val z)

include lim agree

theorem one (z k : Nat) (j : Fin (count r z)) (v : Fin (count (budget s d) z)) (b : Bool) :
    (law (Wide.draws (S.S z) (m z) (q z) (h z)) (uniform (bits z))).real
      {ω | let t := Joint.run k (protocol S hh m q z) (f z)
              (Y (Extra.join r (budget s d) z (j,v)).val z) ω b
           Game.Accept k true t ∧ ¬ (G.plan d hd).Pass
             (Extra.join r (budget s d) z (j,v)).val z k t} =
      Learning.rate (fun u ↦ miss (trials G hh S f X z k b (j,u)) (code s (tries d) z v)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  let E := {t : Joint.Pair (m z) |
    Game.Accept k true (t b) ∧ ¬ (G.plan d hd).Pass
      (Extra.join r (budget s d) z (j,v)).val z k (t b)}
  have src := S.law.exact m q h S.independent
  rw [agree,← Learning.rate_eq]
  refine (Joint.joint_law k (protocol S hh m q z) (f z) (X j.val z) (src z)
    (lim j.val z) E).trans ?_
  apply congrArg _
  ext u
  simp only [E,trials,miss_iff _ _ _ _ (tries_pos d hd z),
    plan,pass_iff,not_exists,← Bool.not_eq_true,probe_iff]
  rfl

theorem per (z k : Nat) (j : Fin (count r z)) :
    mean (fun v : Fin (count (budget s d) z) ↦
      (G.plan d hd).lost hh S f (fun _ ↦ Y)
        (Extra.join r (budget s d) z (j,v)).val z k) =
    diff (fun b ↦ mean (fun u ↦ survival (count s z) (tries d z)
      (total G hh S f X z (clipped q z k) b (j,u)))) := by
  simp only [Book.lost,Cap.amount,mean_diff]
  apply congrArg diff
  funext b
  rw [show (fun u ↦ survival (count s z) (tries d z)
      (total G hh S f X z (clipped q z k) b (j,u))) =
      (fun u ↦ survival (count s z) (tries d z)
        (hits (trials G hh S f X z (clipped q z k) b (j,u))).card) by rfl,
      ← interchange, ← mean_equiv (code s (tries d) z)]
  apply congrArg mean
  funext v
  exact one G d hh S f X Y hd lim agree z _ j v b

theorem equation :
    (G.plan d hd).residual hh S f (Extra.width r (budget s d)) (fun _ ↦ Y) =
      remainder G d hh S f X := by
  funext z k
  unfold Book.residual Randomize.avg
  rw [Extra.split]
  simp only [per G d hh S f X Y hd lim agree,mean_diff,combined,remainder,Cap.amount]
  rfl

end Profile

end Sampler

end Proofs.BeeKEM.Security.Live.Phase.Private.Window
