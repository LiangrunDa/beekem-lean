module

public import Proofs.BeeKEM.Security.PhasePrivateWindowSamplerVote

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

def bad : Counting.Rule m r := fun z j k t ↦ (t.guess == b) && G.low d z j k t

theorem answer_eq (z k : Nat) (j : Fin (count r z)) (t : Transcript (User (m z))) :
    G.probe z j k (Binary.answer b t) = G.probe z j k t := rfl

theorem verdict_eq (z k : Nat) (t : Transcript (User (m z))) :
    verdict k (Binary.answer b (Last.front k t)) = ((Last.front k t).guess == b) := by
  rw [verdict,Binary.answer]
  simp only [(Cost.check_iff _ _ _).mpr (Last.front_safe k t),Bool.true_and]

theorem dense (z k : Nat) (j : Fin (count r z)) (t : Transcript (User (m z)))
    (hz : 0 < d z) :
    let u := Last.front k t
    let x := Binary.answer b u
    bad G d b z j k u = false →
      Lottery.Retry.Dense (d z) (Profile.test k x (G.probe z j k x)) := by
  intro u x no
  have e : Profile.test k x (G.probe z j k x) = fun i ↦
      !(u.guess == b) || G.probe z j k u i := by
    funext i
    rw [Profile.test,answer_eq]
    exact congrArg (fun l ↦ !l || G.probe z j k u i) (verdict_eq b z k t)
  rw [e]
  by_cases hit : (u.guess == b) = true
  · have notlow : ¬ G.low d z j k u = true := fun h ↦ by
      rw [bad,hit,h] at no
      contradiction
    simpa only [hit,Bool.not_true,Bool.false_or] using
      not_not.mp (mt (G.low_iff d z k j u).mpr notlow)
  have all : (hits (fun i ↦ !(u.guess == b) || G.probe z j k u i)).card = count s z := by
    simp [hits,Bool.eq_false_iff.mpr hit]
  rw [Lottery.Retry.Dense,all]
  exact Nat.le_mul_of_pos_left _ hz

def Matches : Prop :=
  ∀ a j z, Y a j z = Binary.dual b a (X j z)

theorem table (ok : Matches X Y b) (z k : Nat) (u : Tickets S m q h r z) :
    Ordinary.table S hh f (Y k u.1.val) z k u.2 false =
      Binary.answer b (Counting.record hh S f X r z k u) := by
  unfold Ordinary.table Ordinary.runs
  simp only [ok k u.1.val z]
  exact Binary.paired b k _ _ _ _ _ false

end Vote

end Sampler

end Proofs.BeeKEM.Security.Live.Phase.Private.Window
