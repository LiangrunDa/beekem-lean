module

public import Proofs.BeeKEM.PPT.Frontier.FairRisk
public import Proofs.BeeKEM.Security.PhasePrivateWindowSamplerProfileSplit

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.FairRows

open IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select
open Phase.Private Phase.Private.Window
open Phase.Learning Phase.Learning.BatchFit.Prune
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Phase.Learning.BatchFit.Prune.Filtered.VCD.Input
open Lottery.Retry (hits)

variable {P : Nat → Suite} {bits m q h r d : Nat → Nat}
    {S : Setup P bits} {hh : ∀ z, 0 < h z}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}
    {X : Nat → Derived.Actors P bits m q}

theorem cleared_false_of_forced {z k a : Nat} (u : Counting.Tickets S m q h r z) (b : Bool)
    (small : d z * a < Phase.Private.count (bitsFor m q) z)
    (few : ∀ ω, let t := Joint.run k (protocol S hh m q z) (f z) (X u.1.val z) ω b
                Game.Accept k true t → Common.clear (q z) (Common.all (m z)) k t = true →
                  2^(forced (q z) k t).card ≤ d z) :
    Sampler.Profile.cleared (sampler m q r) hh S f X z k a b u = false := by
  let ω := sample (n := bits z) (Q := q z+1) (S.T.draws m q h z) u.2
  let t := Joint.run k (protocol S hh m q z) (f z) (X u.1.val z) ω b
  apply Bool.eq_false_iff.mpr
  intro yes
  change ((Live.verdict k t && decide ((hits ((sampler m q r).probe z u.1 k t)).card ≤ a)) &&
    Common.clear (q z) (Common.all (m z)) k t) = true at yes
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at yes
  have win : Game.Accept k true t := by
    simpa only [Game.Accept, Live.verdict, Bool.and_eq_true, Cost.check_iff] using yes.1.1
  have re : Replayed t := Replayed.derived _ _ _ _ _ _ _
  have enough := monotone (dense_forced u.1 k t re yes.2) (few ω win yes.2)
  exact small.not_ge (Nat.le_trans enough (Nat.mul_le_mul_left _ yes.1.2))

theorem matching_of_forced
    (few : ∃ l, ∀ z ≥ l, ∀ k, 1 ≤ k → k ≤ q z+2 →
      ∀ (j : Fin (Phase.Private.count r z)) ω b,
        let t := Joint.run k (protocol S hh m q z) (f z) (X j.val z) ω b
        Game.Accept k true t → Common.clear (q z) (Common.all (m z)) k t = true →
          2^(forced (q z) k t).card ≤ d z) :
    ∀ i, Sampler.Profile.Matching (sampler m q r) d hh S f X i := by
  obtain ⟨l, bound⟩ := few
  intro i
  refine ⟨l, ?_⟩
  intro z hz k pos cap a small
  have empty (b : Bool) (u : Counting.Tickets S m q h r z) :
      Sampler.Profile.cleared (sampler m q r) hh S f X z k a b u = false :=
    cleared_false_of_forced u b small (fun ω ↦ bound z hz k pos cap u.1 ω b)
  have same : Sampler.Profile.cleared (sampler m q r) hh S f X z k a true =
      Sampler.Profile.cleared (sampler m q r) hh S f X z k a false :=
    funext fun u ↦ (empty true u).trans (empty false u).symm
  rw [Tally.distance, same, Nat.dist_self, Nat.mul_zero]
  exact Nat.zero_le _

theorem matching_of_length (lim : ∀ j z ids, Game.QueryBound (X j z ids) (q z+1))
    (few : ∃ l, ∀ z ≥ l, 2^(q z+1) ≤ d z) :
    ∀ i, Sampler.Profile.Matching (sampler m q r) d hh S f X i := by
  obtain ⟨l, bound⟩ := few
  apply matching_of_forced
  refine ⟨l, ?_⟩
  intro z hz k _ _ j ω b t _ _
  have len : t.log.length ≤ q z+1 := (lim j.val z (Derived.tags ω.1)).length _ _ _ _
  exact (Nat.pow_le_pow_right (by decide) ((forced_le _ _ t).trans len)).trans (bound z hz)

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.FairRows
