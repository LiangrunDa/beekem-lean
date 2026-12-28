module

public import Proofs.BeeKEM.PPT.Frontier.InfluenceRates
public import Proofs.BeeKEM.PPT.Frontier.InfluenceFull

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

namespace Influence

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
open Polar (delta high rest)

noncomputable def weight (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r)
    (z k : Nat) (i : Wide.Slot (q z)) (j : Draws S m q z) :=
  margin (scene S m q z k i j) (starts S T z j) (S.fill z)

def finish (S : Setup P bits) (m q : Nat → Nat) (z k : Nat) (i : Wide.Slot (q z))
    (j : Draws S m q z) (l : Line (User (m z))) :=
  (scene S m q z k i j).finish (none,∅) l

theorem realized {U : Type} [DecidableEq U] {p : Suite} {n v : Nat}
    (B : Board U p n) (A : Voters U p n v) (b : Bool) (l : Line U)
    (yes : (B.finish (none,∅) l).guess = true)
    (votes : B.freq A b l ≠ 0) : ∃ a, B.play b (A a) = B.finish (none,∅) l := by
  have positive : 0 < B.votes A b l := Nat.pos_of_ne_zero (by
    intro eq
    exact votes (by simp [Board.freq,eq]))
  unfold Board.votes Paths.count at positive
  obtain ⟨a,mem⟩ := Finset.card_pos.mp positive
  have follows := (mem_filter.mp mem).2
  have eq := (B.route_iff b (none,∅) 0 (A a) l true).mpr follows
  refine ⟨a,(B.win_iff b (A a) (fun t ↦ t = B.finish (none,∅) l)
    (fun _ h ↦ h.symm ▸ yes)).mpr ?_⟩
  rw [eq]
  exact ⟨rfl,rfl⟩

theorem feasible (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r) (z k : Nat)
    (lo : 1 ≤ k) (hi : k ≤ q z+2) (i : Wide.Slot (q z)) (j : Draws S m q z)
    (l : Line (User (m z))) (hit : Screen.Accept k i.val (finish S m q z k i j l))
    (J : Finset Nat) (nonzero : weight S T z k i j l J ≠ 0) :
    TracePlan.Feasible (H z) i (finish S m q z k i j l) := by
  let A := chosen (S.fill z) k (starts S T z j) J
  let B := scene S m q z k i j
  have one : ∃ b, B.freq A b l ≠ 0 := by
    by_contra! none
    apply nonzero
    change B.freq A true l - B.freq A false l = 0
    rw [none,none,sub_zero]
  obtain ⟨b,has⟩ := one
  obtain ⟨a,eq⟩ := realized B A b l hit.1.2 has
  change Polar.trace S T z k a i b j J = finish S m q z k i j l at eq
  let I : Polar.Flags r := fun _ _ ↦ J
  have rel := Polar.visible S T I I z k lo hi a (Subset.rfl) i b j
  have seen := (rel.screen i.val).mpr (eq.symm ▸ hit)
  have run := Training.real_log (Training.flex_bounded (Polar.sent S T I I))
    (S := S) (z := z) (a := a) (i := i) (j := j) (bit := b) (flex := true) (k := k)
  have ready := Cone.feasible run seen.2.2
  rw [rel.exact_on seen.1,eq] at ready
  exact ((same k _ J).feasible (H z) i).mp ready

end Influence

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
