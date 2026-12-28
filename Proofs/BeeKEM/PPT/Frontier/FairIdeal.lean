module

public import Proofs.BeeKEM.PPT.Frontier.FairSigned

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

open BatchFit.Prune

variable {P : Nat → Suite} {bits m q h r d : Nat → Nat}
    {S : Setup P bits} {hh : ∀ z, 0 < h z}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}
    {X : Nat → Derived.Actors P bits m q}

def IdealFits (d : Nat → Nat) (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (r : Nat → Nat) (X : Nat → Derived.Actors P bits m q) : Prop :=
  ∃ l, ∀ z ≥ l, ∀ k, 1 ≤ k → k ≤ q z+2 →
    ∀ (j : Fin (Phase.Private.count r z)) ω,
      let t := Joint.run k (protocol S hh m q z) (f z) (X j.val z) ω false
      Game.Accept k true t → Fits (q z) k (d z) t

theorem IdealFits.both (ok : IdealFits d hh S f r X) :
    ∃ l, ∀ z ≥ l, ∀ k, 1 ≤ k → k ≤ q z+2 →
    ∀ (j : Fin (Phase.Private.count r z)) ω b,
      let t := Joint.run k (protocol S hh m q z) (f z) (X j.val z) ω b
      Game.Accept k true t → Fits (q z) k (d z) t := by
  obtain ⟨l,le⟩ := ok
  refine ⟨l,?_⟩
  intro z hz k pos hi j ω b t
  obtain ⟨y,eq⟩ := Residual.realized (protocol S hh m q z) (f z)
    (fun x ↦ X j.val z (Derived.tags x)) k ω.1 ω.2 (fun _ ↦ b)
  have rel : t = Joint.run k (protocol S hh m q z) (f z) (X j.val z) (ω.1,y) false := eq
  rw [rel]
  exact le z hz k pos hi j _

theorem IdealFits.matching (ok : IdealFits d hh S f r X) (poly : PolyBound d) :
    Matching hh S f r X := by
  apply Bounded.matching
  obtain ⟨l,le⟩ := ok.both
  exact ⟨d,poly,l,fun z hz k pos hi j ω b hit _ ↦ (le z hz k pos hi j ω b hit).2⟩

theorem IdealFits.small (ok : IdealFits d hh S f r X) :
    UniformSmall (Residual.magnitude (Sampler.Profile.outside hh S f X r)) := by
  apply (Sampler.Profile.outside_iff _ _ _ _ _).mpr
  obtain ⟨l,le⟩ := ok.both
  intro i
  refine ⟨l,?_⟩
  intro z hz k pos hi
  have empty (b : Bool) (u : Counting.Tickets S m q h r z) :
      Phase.Private.direct S hh f X r z k b u = false := by
    let ω := sample (n := bits z) (Q := q z+1) (S.T.draws m q h z) u.2
    let t := Joint.run k (protocol S hh m q z) (f z) (X u.1.val z) ω b
    change (Live.verdict k t && !Common.clear (q z) (Common.all (m z)) k t) = false
    apply Bool.eq_false_iff.mpr
    rw [Ne, Bool.and_eq_true, Bool.not_eq_true']
    rintro ⟨yes,no⟩
    have hit : Game.Accept k true t := by
      simpa only [Game.Accept, Live.verdict, Bool.and_eq_true, Cost.check_iff] using yes
    exact Bool.false_ne_true (no.symm.trans (le z hz k pos hi u.1 ω b hit).1)
  have same : Phase.Private.direct S hh f X r z k true =
      Phase.Private.direct S hh f X r z k false :=
    funext fun u ↦ (empty true u).trans (empty false u).symm
  rw [Tally.distance, same, Nat.dist_self, Nat.mul_zero]
  exact Nat.zero_le _

end FairRows

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
