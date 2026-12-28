module

public import Proofs.BeeKEM.PPT.Frontier.FairCut
public import Proofs.BeeKEM.PPT.Frontier.FairMatch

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

variable {P : Nat → Suite} {bits m q h r : Nat → Nat}
    {S : Setup P bits} {hh : ∀ z, 0 < h z}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}
    {X : Nat → Derived.Actors P bits m q}

def Bounded (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (r : Nat → Nat) (X : Nat → Derived.Actors P bits m q) : Prop :=
  ∃ d, PolyBound d ∧ ∃ l, ∀ z ≥ l, ∀ k, 1 ≤ k → k ≤ q z+2 →
    ∀ (j : Fin (Phase.Private.count r z)) ω b,
      let t := Joint.run k (protocol S hh m q z) (f z) (X j.val z) ω b
      Game.Accept k true t → Common.clear (q z) (Common.all (m z)) k t = true →
        2^(forced (q z) k t).card ≤ d z

theorem Bounded.matching (bound : Bounded hh S f r X) : Matching hh S f r X := by
  obtain ⟨d,⟨e,l,poly⟩,n,le⟩ := bound
  intro i
  refine ⟨e,matching_of_forced ?_ i⟩
  refine ⟨max l n,?_⟩
  intro z hz k pos hi j ω b t hit free
  have cost := le z (le_of_max_le_right hz) k pos hi j ω b hit free
  exact cost.trans ((poly z (le_of_max_le_left hz)).trans (Nat.pow_le_pow_left (Nat.le_succ z) e))

theorem matching_of_short (lim : ∀ j z ids, Game.QueryBound (X j z ids) (q z+1))
    (short : PolyBound fun z ↦ 2^(q z+1)) : Matching hh S f r X := by
  obtain ⟨e,l,poly⟩ := short
  exact fun i ↦ ⟨e,matching_of_length lim
    ⟨l,fun z hz ↦ (poly z hz).trans (Nat.pow_le_pow_left (Nat.le_succ z) e)⟩ i⟩

theorem log_budget {e : Nat} (short : ∃ l, ∀ z ≥ l, q z ≤ e * Nat.log 2 z) :
    PolyBound fun z ↦ 2^(q z+1) := by
  obtain ⟨l,le⟩ := short
  refine ⟨e+1,max 2 l, fun z hz ↦ ?_⟩
  have large := le_of_max_le_left hz
  have size := le z (le_of_max_le_right hz)
  change 2^(q z+1) ≤ z^(e+1)
  rw [pow_succ, pow_succ]
  refine Nat.mul_le_mul ?_ large
  refine (Nat.pow_le_pow_right (by decide : 0 < 2) size).trans ?_
  rw [Nat.mul_comm, pow_mul]
  exact Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega : z ≠ 0)) _

end FairRows

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
