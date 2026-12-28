module

public import Proofs.BeeKEM.PPT.Frontier.OmissionBudget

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

namespace Omission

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

open Polar (Flags Fast sent)
open Levels.Family (cut)
open Moving (available)

open Influence (weight finish pool cost)
open Phase.Learning (mean_switch mean_sum)

open Influence (domain)
open ScreenLog (masked)
open Polar (mask)

def Affordable (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r)
    (e d z : Nat) : Prop :=
  ∀ k, 1 ≤ k → k ≤ q z+2 → ∀ i j, ∀ l ∈ rated S T z k i j,
    priced m q e d z k i (finish S m q z k i j l) (weight S T z k i j l)

noncomputable def loss (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r)
    (d : Nat) : Amount :=
  fun z k ↦
    let w := clipped q z k
    let R := range (q z+1)
    ∑ i, mean fun j ↦ ∑ l ∈ rated S T z w i j,
      let D := domain m q z w i (finish S m q z w i j l)
      let f := weight S T z w i j l
      f R - (if (R \ D).card ≤ d then f D else 0)

variable {e d : Nat}

theorem Affordable.eq (ok : Affordable S T e d z) (k : Nat) (lo : 1 ≤ k) :
    residual S T e d z k = loss S T d z k := by
  have hlo := clipped_pos q z lo
  have hhi := clipped_le q z k
  unfold residual loss
  refine sum_congr rfl fun i _ ↦ congrArg mean (funext fun j ↦ sum_congr rfl fun l mem ↦ ?_)
  exact congrArg (_ - ·) (pay S T e d z _ hlo hhi i j l mem (ok _ hlo hhi i j l mem))

theorem iff_small (ok : ∀ᶠ z in Filter.atTop, Affordable S T e d z) :
    UniformSmall (magnitude (residual S T e d)) ↔ UniformSmall (magnitude (loss S T d)) := by
  rw [UniformSmall.iff_accuracy,UniformSmall.iff_accuracy]
  obtain ⟨N,late⟩ := Filter.eventually_atTop.mp ok
  constructor <;> intro yes a <;> obtain ⟨M,good⟩ := yes a <;>
    exact ⟨max M N, fun z hz k lo ↦ by
      obtain ⟨u,v⟩ := max_le_iff.mp hz
      have h := good z u k lo
      simp only [magnitude,(late z v).eq k lo] at h ⊢
      exact h⟩

end Omission

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
