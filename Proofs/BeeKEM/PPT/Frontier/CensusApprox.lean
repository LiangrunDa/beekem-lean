module

public import Proofs.BeeKEM.PPT.Frontier.CensusError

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
    {C : Gate m q} {Y : Shelf P m q r}

def Approximates (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r) : Prop :=
  ∀ e, ∃ (Y : Shelf P m q r) (d : Nat) (ε : Nat → ℝ), Fast S Y ∧
    Accuracy e (fun z _ ↦ ENNReal.ofReal (ε z)) ∧
    ∀ᶠ z in Filter.atTop, 0 ≤ ε z ∧ Estimates S T (change Y T) (cheap m q d) z (ε z)

theorem of_small {d : Nat} (hy : Fast S Y)
    (ok : Paths.SmallBias (Estimates S T (change Y T) (cheap m q d))) :
    Approximates S T := by
  obtain ⟨ε,tiny,est⟩ := ok
  have low : UniformSmall (fun z _ ↦ ENNReal.ofReal (ε z)) := ⟨_,tiny,fun _ _ _ ↦ le_rfl⟩
  exact fun e ↦ ⟨Y,d,ε,hy,low.accuracy e,est⟩

theorem of_equal {d : Nat} (hy : Fast S Y)
    (ok : ∀ᶠ z in Filter.atTop, Agrees S T (change Y T) (cheap m q d) z) :
    Approximates S T := by
  refine of_small (d := d) hy ⟨fun _ ↦ 0,?_,ok.mono fun _ h ↦ ⟨le_rfl,h.zero⟩⟩
  simp only [ENNReal.ofReal_zero]
  exact Negligible.zero

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem tiny (b : Boxes p) (hk : HKR S W) (se : SingleCPA S W)
    (client : FlexClient (channel S W m) W T) (ok : Approximates S T) :
    UniformSmall (magnitude (totalFlex pos S T)) := by
  obtain ⟨c,n,poly⟩ := (bounded p.size.queries).add (PolyBound.const 1)
  obtain ⟨a,l,four⟩ := PolyBound.const 4
  refine UniformSmall.iff_accuracy.mpr fun e ↦ ?_
  obtain ⟨Y,d,ε,fast,acc,est⟩ := ok (e+1+c+a)
  have near := close d b hk se client fast
  have first := acc.scale (d := e+1+c) (a := a) (f := fun _ ↦ 4) four
  obtain ⟨N,hN⟩ := first.scale (d := e+1) (a := c) (f := fun z ↦ q z+1) poly
  obtain ⟨M,hM⟩ := Filter.eventually_atTop.mp est
  have bound : Accuracy (e+1) (magnitude (balance S T (change Y T) (cheap m q d))) := by
    refine ⟨max N M,fun z hz k lo ↦ ?_⟩
    obtain ⟨large,late⟩ := max_le_iff.mp hz
    have he := hM z late
    refine (mul_le_mul_right (balance_bound he.1 he.2 lo) _).trans ?_
    simpa only [Nat.cast_ofNat] using hN z large k lo
  refine ((near.accuracy (e+1)).add bound).mono fun z k _ ↦ ?_
  simp only [magnitude,← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  simpa only [sub_add_cancel] using abs_add_le
    (totalFlex pos S T z k - balance S T (change Y T) (cheap m q d) z k)
      (balance S T (change Y T) (cheap m q d) z k)

end Census

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
