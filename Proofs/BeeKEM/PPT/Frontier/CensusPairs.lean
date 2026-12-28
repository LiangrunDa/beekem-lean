module

public import Proofs.BeeKEM.PPT.Frontier.CensusEntries
public import Proofs.BeeKEM.PPT.Frontier.CensusMixed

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

namespace Census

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
open Training (flexActors actual)
open scoped ENNReal

variable {τ : Nat → Type} {V : Phase.Private.Tagged P bits m q τ s}
    {Y : Shelf P m q r} {C : Gate m q}

variable (S T Y C)

def Checks (z : Nat) (ε : ℝ) :=
  ∀ k, 1 ≤ k → k ≤ q z+2 → ∀ i j, ∀ a < q z+1, ∀ c < q z+1, ∀ l ∈ pool S T Y C z k i j,
    Asks a l → Reads c l →
      |box (matrix S T Y z k i j) a c l| ≤ ε * weight (matrix S T Y z k i j) a c l

def Equal (z : Nat) :=
  ∀ k, 1 ≤ k → k ≤ q z+2 → ∀ i j, ∀ a < q z+1, ∀ c < q z+1, ∀ l ∈ pool S T Y C z k i j,
    Asks a l → Reads c l → box (matrix S T Y z k i j) a c l = 0

variable {S T Y C} {ε : ℝ} {k : Nat}

theorem Equal.checks (eq : Equal S T Y C z) : Checks S T Y C z 0 := by
  intro k lo hi i j a ha c hc l mem snap ask
  rw [eq k lo hi i j a ha c hc l mem snap ask,abs_zero,zero_mul]

theorem equal_small (eq : ∀ᶠ z in Filter.atTop, Equal S T Y C z) :
    Paths.SmallBias (Checks S T Y C) := by
  refine ⟨fun _ ↦ 0,?_,eq.mono fun _ h ↦ ⟨le_rfl,h.checks⟩⟩
  simp only [ENNReal.ofReal_zero]
  exact Negligible.zero

theorem cells (ne : 0 ≤ ε) (ok : Checks S T Y C z ε) (lo : 1 ≤ k)
    (hi : k ≤ q z+2) (i : Wide.Slot (q z)) (j : Draws S m q z) :
    |delta S T (change Y T) C z k i j| ≤ ((q z+1 : Nat) : ℝ)^2 * (4 * ε) := by
  unfold delta
  rw [starts_change]
  exact Board.bound _ _ _ _ (limited S T z j) ε ne (ok k lo hi i j)

theorem cell_bound (ne : 0 ≤ ε) (ok : Checks S T Y C z ε) (lo : 1 ≤ k) :
    magnitude (balance S T (change Y T) C) z k ≤
      (((q z+1)^3 * 4 : Nat) : ℝ≥0∞) * ENNReal.ofReal ε := by
  let d := ((q z+1 : Nat) : ℝ)^2 * (4 * ε)
  have bound : |balance S T (change Y T) C z k| ≤ ((q z+1 : Nat) : ℝ) * d := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have point (i : Wide.Slot (q z)) :
        |mean (delta S T (change Y T) C z (clipped q z k) i)| ≤ d :=
      avg_bound (by exact Nat.pow_pos (by decide)) (cells ne ok
        (clipped_pos q z lo) (clipped_le q z k) i)
    refine (Finset.sum_le_sum (fun i _ ↦ point i)).trans_eq ?_
    simp [Wide.Slot]
  refine (ENNReal.ofReal_le_ofReal bound).trans_eq ?_
  have scale : ((q z+1 : Nat) : ℝ) * d = (((q z+1)^3 * 4 : Nat) : ℝ) * ε := by
    unfold d
    push_cast
    ring
  rw [scale,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast]

theorem cells_small (pq : PolyBound q) (ok : Paths.SmallBias (Checks S T Y C)) :
    UniformSmall (magnitude (balance S T (change Y T) C)) := by
  obtain ⟨ε,tiny,est⟩ := ok
  obtain ⟨n,h⟩ := Filter.eventually_atTop.mp est
  have poly : PolyBound (fun z ↦ (q z+1)^3 * 4) :=
    by
      have v := pq.add (PolyBound.const 1)
      simpa only [pow_succ,pow_zero,one_mul] using
        (((v.mul v).mul v).mul (PolyBound.const 4))
  refine UniformSmall.iff_accuracy.mpr fun a ↦ ?_
  obtain ⟨l,le⟩ := (tiny.mul_poly poly) a
  refine ⟨max n l,fun z hz k lo ↦ ?_⟩
  obtain ⟨late,large⟩ := max_le_iff.mp hz
  exact (mul_le_mul_right (cell_bound (h z late).1 (h z late).2 lo) _).trans (le z large)

end Census

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
