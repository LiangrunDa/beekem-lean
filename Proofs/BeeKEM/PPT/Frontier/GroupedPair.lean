module

public import Proofs.BeeKEM.PPT.Frontier.GroupedDistribution

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select
open Live.Wide.Select.Levels
open Live.Wide.Select.Levels.Online
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Oracle
open Layers (Seat Card card cardEncoding Cell cellEnc)
open Phase.Private (flexPlayer totalFlex)
open Phase.Private.Window

namespace Grouped

variable {P : Nat → Suite} {bits m q r s L d N : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P} {p : Inputs S W m q r}
    {T : Phase.Private.Tagged P bits m q σ r}
    {U : Nat → Phase.Private.Tagged P bits m q σ r}
    {z : Nat}

local notation "H" => Varying.height q
local notation "pos" => Varying.positive q

open Training (Draws side)
open Lottery.AddressSampler (rank)

open Phase.Private (count)
open Classical

open Notice (transform)
open Oracle.RandomBits (clipped clipped_pos clipped_le)
open Residual (magnitude Amount)
open Lottery.Retry (mean mean_diff)
open Training (flexActors)
open scoped ENNReal

open Census (Board Voters Line scene starts)
open Finset
open Polar (delta)

open Polar (Flags Fast)
open Levels.Family (cut)
open Moving (available)

open Influence (weight finish pool cost)
open Phase.Learning (mean_switch mean_sum)

open ScreenLog (masked)
open Omission (grants)
open Moving (slices)
open Select.Meter (Actor)

variable {k : Nat}
variable (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r)

def fresh {M Q : Nat} (k n : Nat) : Test M Q := fun i t ↦ Initial k i t n

variable (lo : 1 ≤ k) (hi : k ≤ q z+2) (few : m z ≤ 1)
include lo hi few

theorem real_two (J : Finset Nat) (sub : J ⊆ both) :
    Seen S T J z k (fun _ t ↦ Replay.RealLog (q z) (pos z) k t) := by
  intro a i b j t hit
  have run := (real S T user both J z k lo hi a sub i b j hit).1
  rwa [whole_log few lo] at run

theorem classify (J : Finset Nat) (sub : J ⊆ both) :
    Seen S T J z k (fun i t ↦
      let D := domain (pos z) user both k i t
      (both = D ↔ ¬ excluded k i t) ∧
      ({0} = D ↔ Initial k i t 1) ∧
      ({1} = D ↔ Initial k i t 0) ∧
      ∅ ≠ D) :=
  fun a i b j hit ↦ identify_two (real_two S T lo hi few J sub a i b j hit) hit lo few

theorem peak_two :
    peak S T user both z k =
      score S T user both z k (fun i t ↦ ¬ excluded k i t) +
      score S T user {1} z k (fresh k 0) + score S T user {0} z k (fresh k 1) := by
  let f (J : Finset Nat) := score S T user J z k (fun i t ↦ J = domain (pos z) user both k i t)
  have idle : f ∅ = 0 :=
    zero fun a i b j hit ↦ (classify S T lo hi few ∅ (empty_subset _) a i b j hit).2.2.2
  have left : f {0} = score S T user {0} z k (fresh k 1) :=
    equal fun a i b j hit ↦ (classify S T lo hi few {0} (by decide) a i b j hit).2.1
  have right : f {1} = score S T user {1} z k (fresh k 0) :=
    equal fun a i b j hit ↦ (classify S T lo hi few {1} (by decide) a i b j hit).2.2.1
  have full : f both = score S T user both z k (fun i t ↦ ¬ excluded k i t) :=
    equal fun a i b j hit ↦ (classify S T lo hi few both Subset.rfl a i b j hit).1
  have sets : both.powerset = {∅, {0}, {1}, both} := by decide
  change ∑ J ∈ both.powerset, f J = _
  rw [sets,sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),
    sum_singleton,idle,left,right,full]
  ring

theorem original_two :
    score S T user both z k (fun _ _ ↦ True) =
      score S T user both z k (fun i t ↦ ¬ excluded k i t) +
      (score S T user both z k (fresh k 0) + score S T user both z k (fresh k 1)) := by
  have both_split : score S T user both z k (excluded k) =
      score S T user both z k (fresh k 0) + score S T user both z k (fresh k 1) := by
    refine split ?_
    intro a i b j t hit
    refine ⟨Iff.rfl,fun h ↦ ?_⟩
    exact Nat.zero_ne_one (initial_unique (real_two S T lo hi few both Subset.rfl a i b j hit)
      hit few h.1 h.2)
  rw [← both_split]
  exact split fun _ _ _ _ _ ↦
    ⟨(iff_true_intro (or_comm.mp (Classical.em _))).symm,fun h ↦ h.1 h.2⟩

end Grouped

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
