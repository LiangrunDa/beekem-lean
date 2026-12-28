module

public import Proofs.BeeKEM.PPT.Frontier.GroupedSeries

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

def Budget (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r)
    (c : Index) (e : Nat) (R : Finset Nat) (z : Nat) : Prop :=
  ∀ k, 1 ≤ k → k ≤ q z+2 → ∀ a i b j, ∀ I ⊆ R, ∀ J ⊆ I,
    let t := trace S T z k c a i b j J
    let u := masked (mask c k I) t
    Screen.Accept k i.val t → Cuts.Full (pos z) k i u → RunBook.price (pos z) k i u ≤ e

noncomputable def peak (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r)
    (c : Index) (R : Finset Nat) : Amount :=
  fun z k ↦ ∑ J ∈ R.powerset, score S T c J z k (fun i t ↦ J = domain (pos z) c R k i t)

variable {c : Index} {e : Nat} {R : Finset Nat}

theorem Budget.eq (ok : Budget S T c e R z) (k : Nat) (lo : 1 ≤ k) (hi : k ≤ q z+2) :
    collect S T c e R z k = peak S T c R z k := by
  refine sum_congr rfl fun J mem ↦ ?_
  rw [series_eq]
  refine congrArg mean (funext fun a ↦ sum_congr rfl fun i _ ↦ congrArg diff
    (funext fun b ↦ congrArg mean (funext fun j ↦ ?_)))
  let t := trace S T z k c a i b j J
  by_cases hit : Screen.Accept k i.val t
  · dsimp only [t] at hit
    simp only [and_iff_right hit]
    refine identify R _ J (filter_subset _ _) (fun I ↦ offered (pos z) c e k I i t)
      (fun I sub h ↦ ?_) (mem_powerset.mp mem)
    obtain ⟨run,seen,ready⟩ := real S T c I J z k lo hi a h i b j hit
    refine (Ranges.price_iff m q r e z k a i _ run seen).trans ?_
    rw [Ranges.cheap,and_iff_left_of_imp (ok k lo hi a i b j I sub J h hit)]
    exact test _ _ _ _ lo i t ready _ sub
  dsimp only [t] at hit
  simp only [hit,false_and,ite_false,mul_zero,sum_const_zero]

theorem budget_two (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r)
    (c : Index) (R : Finset Nat) (few : m z ≤ 1) : Budget S T c 2 R z := by
  intro k lo hi a i b j I _ J sub t u hit _
  obtain ⟨run,seen,_⟩ := real S T c I J z k lo hi a sub i b j hit
  exact duo_price few run seen

end Grouped

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
