module

public import Proofs.BeeKEM.PPT.Frontier.FairFinal

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Phase.Private Phase.Private.Window
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Phase.Learning.BatchFit.Prune.Filtered.VCD.Input
open Phase.Learning
open Select.Meter (Actor)
open Lottery.Retry (mean mean_const)
open scoped ENNReal
open Phase.Traffic
open Lottery.AddressSampler (rank)
open Cslib Turing.MultiTapeTM ComputableInPolyTime

namespace FairRows

open Phase.Learning.BatchFit.Prune
open Sampler.Profile
open Lottery.Retry (hits)
open Oracle.RandomBits (clipped)
open Residual (magnitude)

variable {P : Nat → Suite} {bits m q h r d : Nat → Nat}
    {S : Setup P bits} {hh : ∀ z, 0 < h z}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}
    {X Y : Training.Panel.Players P bits m q}

def Scored (d : Nat → Nat) (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)) (r : Nat → Nat)
    (X : Training.Panel.Players P bits m q) : Prop :=
  ∃ l, ∀ z ≥ l, ∀ k, 1 ≤ k → k ≤ q z+2 →
    ∀ (j : Fin (Phase.Private.count r z)) ω b,
      let t := Joint.run k (protocol S hh m q z) (f z) (X k j.val z) ω b
      Game.Accept k true t → Fits (q z) k (d z) t

noncomputable def portionLeft (d : Nat → Nat) (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)) (r : Nat → Nat)
    (X : Training.Panel.Players P bits m q) : Residual.Amount :=
  Cap.amount q fun z k ↦ diff (fun b ↦ average
    (survival (Phase.Private.count (bitsFor m q) z) (Sampler.tries d z))
    (total (sampler m q r) hh S f (X k) z k b))

theorem Scored.small (ok : Scored d hh S f r X) (pos : ∀ z, 0 < d z) :
    UniformSmall (magnitude (portionLeft d hh S f r X)) := by
  let U := fun z k ↦ total (sampler m q r) hh S f (X k) z k
  let marks := fun z k ↦ Sampler.Profile.marked (sampler m q r) hh S f (X k) z k
  unfold portionLeft
  refine (Sampler.Profile.transfer d pos (bitsFor m q) q U).small ?_
  rw [UniformSmall.iff_accuracy]
  intro i
  apply (Sampler.Profile.accuracy_iff (s := bitsFor m q) (q := q) d pos (Counting.positive S m q h r) U marks
    (fun z k ↦ Sampler.Profile.marked_eq (sampler m q r) hh S f (X k) z k) i).mp
  obtain ⟨l,le⟩ := ok
  refine ⟨l,?_⟩
  intro z hz k hk hi a low
  have empty (b : Bool) (u : Counting.Tickets S m q h r z) : marks z k a b u = false := by
    let ω := sample (n := bits z) (Q := q z+1) (S.T.draws m q h z) u.2
    let t := Joint.run k (protocol S hh m q z) (f z) (X k u.1.val z) ω b
    apply Bool.eq_false_iff.mpr
    intro yes
    change (Live.verdict k t && decide ((hits ((sampler m q r).probe z u.1 k t)).card ≤ a)) = true at yes
    rw [Bool.and_eq_true, decide_eq_true_eq] at yes
    have win : Game.Accept k true t := by
      simpa only [Game.Accept, Live.verdict, Bool.and_eq_true, Cost.check_iff] using yes.1
    have re : Replayed t := Replayed.derived _ _ _ _ _ _ _
    exact low.not_ge ((hit u.1 re (le z hz k hk hi u.1 ω b win)).trans (Nat.mul_le_mul_left _ yes.2))
  have same : marks z k a true = marks z k a false :=
    funext fun u ↦ (empty true u).trans (empty false u).symm
  rw [Tally.distance,same,Nat.dist_self,Nat.mul_zero]
  exact Nat.zero_le _

end FairRows

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
