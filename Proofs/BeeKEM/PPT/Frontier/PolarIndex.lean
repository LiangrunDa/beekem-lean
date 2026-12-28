module

public import Proofs.BeeKEM.PPT.Frontier.PolarImages
public import Proofs.BeeKEM.PPT.Frontier.PolarPick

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

namespace Polar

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

variable {I J : Flags r}

namespace Tuples

open Finset

theorem wide (q : Nat → Nat) (d z : Nat) : (q z + 1)^d ≤ count (size q d) z :=
  Nat.le_pow_clog (by decide : 1 < 2) _

theorem polynomial (p : Inputs S W m q r) (d : Nat) : PolyBound (count (size q d)) := by
  have pa : PolyBound (amount q d) :=
    bounded ((unary_pow d).comp (unary_add' p.size.queries (.const 1)))
  obtain ⟨c,u,le⟩ := pa
  have pn : PolyBound (fun z ↦ amount q d z - 1) :=
    ⟨c,u,fun z hz ↦ (Nat.sub_le _ _).trans (le z hz)⟩
  have eq : count (size q d) = fun z ↦ Sampler.Bucket.half (amount q d z - 1) := by
    funext z
    have h : 1 ≤ amount q d z := Nat.pow_pos (Nat.succ_pos _)
    rw [Sampler.Bucket.half,Nat.sub_add_cancel h]
    rfl
  rw [eq]
  exact Sampler.Bucket.half_poly pn

noncomputable def row (q : Nat → Nat) (d z : Nat) (f : Finset Nat → Finset Nat → ℝ)
    (B : Finset (Fin d)) : ℝ :=
  mean fun j : Fin (count (size q d) z) ↦ f (select (q z) d j.val univ) (select (q z) d j.val B)

theorem row_sum (q : Nat → Nat) (d z : Nat) (f : Finset Nat → Finset Nat → ℝ) :
    (∑ u ∈ (range (q z+1)).powersetCard d, delta (f u) u) =
    (count (size q d) z : ℝ) * ∑ B ∈ (univ : Finset (Fin d)).powerset,
      (-1 : ℝ) ^ (d - B.card) * row q d z f B := by
  have nonzero : (count (size q d) z : ℝ) ≠ 0 := by
    exact_mod_cast (Phase.Private.positive (size q d) z).ne'
  rw [← sorted_sum _ _ _ (wide q d z) (fun u ↦ delta (f u) u)]
  simp only [row,mean,← mul_div_assoc,← sum_div,mul_div_cancel₀ _ nonzero,mul_sum]
  rw [sum_comm (s := (univ : Finset (Fin d)).powerset)]
  refine sum_congr rfl fun j _ ↦ (group (q z) d j.val f ?_).symm
  intro eq
  subst d
  simpa [Phase.Private.count,size,amount] using j.isLt

end Tuples

end Polar

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
