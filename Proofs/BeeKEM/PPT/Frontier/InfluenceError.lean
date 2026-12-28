module

public import Proofs.BeeKEM.PPT.Frontier.InfluenceActive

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

noncomputable def mass (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r)
    (z k : Nat) (i : Wide.Slot (q z)) (j : Draws S m q z) (l : Line (User (m z))) : ℝ :=
  let B := scene S m q z k i j
  let A := chosen (S.fill z) k (starts S T z j) (range (q z+1))
  B.freq A true l + B.freq A false l

theorem mass_le (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r)
    (z k : Nat) (i : Wide.Slot (q z)) (j : Draws S m q z) (L : Finset (Line (User (m z)))) :
    ∑ l ∈ L, mass S T z k i j l ≤ 2 := by
  let B := scene S m q z k i j
  let A := chosen (S.fill z) k (starts S T z j) (range (q z+1))
  simp only [mass,sum_add_distrib]
  rw [← one_add_one_eq_two]
  exact add_le_add (B.freq_le A true L) (B.freq_le A false L)

def Relative (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r)
    (d z : Nat) (ε : ℝ) : Prop :=
  ∀ k, 1 ≤ k → k ≤ q z+2 → ∀ i j, ∀ l ∈ pool S T z k i j,
    let t := finish S m q z k i j l
    let R := range (q z+1)
    let f := weight S T z k i j l
    Screen.Accept k i.val t →
      |f R - partialSum f R (domain m q z k i t) d| ≤ ε * mass S T z k i j l

def Approaches (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r) : Prop :=
  ∀ e, ∃ (d : Nat) (ε : Nat → ℝ), Accuracy e (fun z _ ↦ ENNReal.ofReal (ε z)) ∧
    ∀ᶠ z in Filter.atTop, 0 ≤ ε z ∧ Relative S T d z (ε z)

variable {d k : Nat} {ε : ℝ}

theorem Relative.sum_bound (ok : Relative S T d z ε) (ne : 0 ≤ ε)
    (lo : 1 ≤ k) (hi : k ≤ q z+2) (i : Wide.Slot (q z)) (j : Draws S m q z) :
    |∑ l ∈ pool S T z k i j, term S T d z k i j l| ≤ 2 * ε := by
  have le (l) (mem : l ∈ pool S T z k i j) : |term S T d z k i j l| ≤ ε * mass S T z k i j l := by
    rw [term_eq S T d z _ lo hi]
    split
    · exact ok k lo hi i j l mem (by assumption)
    rw [abs_zero]
    simp only [mass,Board.freq]
    positivity
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum le).trans ?_)
  rw [← mul_sum,mul_comm 2 ε]
  exact mul_le_mul_of_nonneg_left (mass_le _ _ _ _ _ _ _) ne

theorem Relative.bound (ok : Relative S T d z ε) (ne : 0 ≤ ε) (lo : 1 ≤ k) :
    magnitude (Polar.rest S T d) z k ≤
      (((q z + 1)*2 : Nat) : ℝ≥0∞) * ENNReal.ofReal ε := by
  have point : |Polar.rest S T d z k| ≤ (((q z + 1)*2 : Nat) : ℝ) * ε := by
    rw [collect]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum (fun i _ ↦ Census.avg_bound (by exact Nat.pow_pos (by decide))
      (ok.sum_bound ne (clipped_pos q z lo) (clipped_le q z k) i))).trans_eq ?_
    simp [Wide.Slot,mul_assoc]
  exact (ENNReal.ofReal_le_ofReal point).trans_eq (by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast])

theorem Approaches.precision (pq : PolyBound q) (ok : Approaches S T) (e : Nat) :
    ∃ d, Accuracy e (magnitude (Polar.rest S T d)) := by
  obtain ⟨c,n,poly⟩ := (pq.add (PolyBound.const 1)).mul (PolyBound.const 2)
  obtain ⟨d,ε,acc,event⟩ := ok (e+c)
  obtain ⟨a,ha⟩ := acc.scale (d := e) (a := c) (f := fun z ↦ (q z+1)*2) poly
  obtain ⟨b,hb⟩ := Filter.eventually_atTop.mp event
  refine ⟨d,max a b,fun z hz k lo ↦ ?_⟩
  obtain ⟨u,v⟩ := max_le_iff.mp hz
  obtain ⟨ne,good⟩ := hb z v
  exact (mul_le_mul_right (good.bound ne lo) _).trans (ha z u k lo)

end Influence

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
