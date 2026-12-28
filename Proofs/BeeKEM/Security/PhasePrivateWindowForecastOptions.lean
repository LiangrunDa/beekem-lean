module

public import Proofs.BeeKEM.Security.PhasePrivateWindowOptionsMain
public import Proofs.BeeKEM.Security.PhasePrivateWindowForecastMain

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Private.Window

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Meter (Actor)
open Oracle
open Learning Learning.BatchFit Learning.BatchFit.Prune
open Sampling (Setup)
open Learning.BatchFit.Prune.Filtered.VCD.Input
open Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Meter
  (seeds steps plainTrace derivedTrace mode)

variable {P : Nat → Suite} {bits m q h r s L W N n a : Nat → Nat} {σ : Nat → Type}
open Pack (Feature Online)
open Cost (Tick)
open Lottery.Retry (mean mean_const)
open Residual (Amount magnitude)
open RandomBits (clipped)

open Pack.Meter (Routine)

open Pack.Labeling (Limits Buckets Site coor)
open Neighborhood (Coord value)
open Joint (limits)
open Peel.Product
open Sampler.Bucket (Layout)

namespace Forecast

variable (C : Models m q r) (a : Nat → Nat) (b : Nat)
    (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (X : Nat → Derived.Actors P bits m q)
    (A : Original P bits m σ r) (T : Tagged P bits m q σ r)

open Sampler.Bucket (loss price_poly coin_poly loss_pos)

variable {unit : Nat → Nat}
    (pm : PolyBound m) (pq : PolyBound q) (pa : PolyBound (fun z ↦ 2^(a z)))
    (pu : PolyBound unit) (ready : Fast C)

def options : Options m q r where
  s := Sampler.Bucket.coinCount (slots m q)
  L _ := 1
  W _ := 4
  d := loss (slots m q) a b
  unit := unit
  G := (layout C).sampler
  hd := loss_pos (slots m q) a b
  pd := price_poly (slots_poly pm pq) pa b
  ps := coin_poly (slots_poly pm pq)
  pu := pu
  pL := PolyBound.const 1
  fast := (layout C).cheap (slots_poly pm pq) (fast C ready)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

def Accurate (i : Nat) := Accuracy i (magnitude fun z k ↦ mean (gap C a b hh S f X z k))

theorem exact_risk {i : Nat} (ok : Accurate C a b hh S f X i) :
    let B := options C a b pm pq pa pu ready
    Accuracy i (magnitude (B.G.lack B.d hh S f X)) := by
  intro B
  apply Accuracy.mono ok
  intro z k _
  apply ENNReal.ofReal_le_ofReal
  have nn : 0 ≤ B.G.lack B.d hh S f X z k :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg) (Nat.cast_nonneg _)
  rw [abs_of_nonneg nn]
  refine le_trans ?_ (le_abs_self _)
  apply Common.Sample.mean_le
  intro j
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro ω no good
  apply no
  apply (layout C).dense a b _ j _ _ _ (few _ _ _ good)
  rw [← Last.single]
  exact Replayed.derived _ _ _ _ _ _ _
end Forecast

end Proofs.BeeKEM.Security.Live.Phase.Private.Window
