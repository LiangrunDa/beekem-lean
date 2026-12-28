module

public import Proofs.BeeKEM.PPT.Frontier.GroupedPair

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

noncomputable def gap (n : Nat) : Amount :=
  fun z k ↦ score S T user both z k (fresh k n) -
    score S T user (both.erase n) z k (fresh k n)

noncomputable def pairGap : Amount :=
  fun z k ↦
    let w := clipped q z k
    gap S T 0 z w + gap S T 1 z w

theorem pairGap_eq (few : m z ≤ 1) (k : Nat) (lo : 1 ≤ k) :
    remainder S T user both z k = pairGap S T z k := by
  have hw := clipped_pos q z lo
  have up := clipped_le q z k
  dsimp only [remainder,pairGap,gap]
  rw [original_two S T hw up few, peak_two S T hw up few,
    show both.erase 0 = {1} by decide, show both.erase 1 = {0} by decide]
  ring

theorem pairGap_iff (few : ∀ᶠ z in Filter.atTop, m z ≤ 1) :
    UniformSmall (magnitude (remainder S T user both)) ↔ UniformSmall (magnitude (pairGap S T)) := by
  rw [UniformSmall.iff_accuracy,UniformSmall.iff_accuracy]
  obtain ⟨N,late⟩ := Filter.eventually_atTop.mp few
  constructor <;> intro yes a <;> obtain ⟨M,good⟩ := yes a <;>
    exact ⟨max M N, fun z hz k lo ↦ by
      obtain ⟨u,v⟩ := max_le_iff.mp hz
      have h := good z u k lo
      simp only [magnitude,pairGap_eq S T (late z v) k lo] at h ⊢
      exact h⟩

def Agrees (z : Nat) : Prop :=
  ∀ k, 1 ≤ k → k ≤ q z+2 → ∀ n ∈ both,
    score S T user both z k (fresh k n) = score S T user (both.erase n) z k (fresh k n)

theorem negligible (ok : ∀ᶠ z in Filter.atTop, Agrees S T z) :
    UniformSmall (magnitude (pairGap S T)) := by
  obtain ⟨N,late⟩ := Filter.eventually_atTop.mp ok
  refine UniformSmall.iff_accuracy.mpr fun _ ↦ ⟨N,fun z hz k lo ↦ ?_⟩
  have eq := late z hz _ (clipped_pos q z lo) (clipped_le q z k)
  simp [magnitude,pairGap,gap,eq 0 (by decide),eq 1 (by decide)]

end Grouped

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
