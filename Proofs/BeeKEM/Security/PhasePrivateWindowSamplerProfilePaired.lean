module

public import Proofs.BeeKEM.Security.PhasePrivateWindowSamplerProfileMatching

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

variable {P : Nat → Suite} {bits m q h r s L W N : Nat → Nat} {σ : Nat → Type}
open Pack (Feature Online)
open Cost (Tick)
open Lottery.Retry (mean mean_const)
open Residual (Amount magnitude)
open RandomBits (clipped)

open Pack.Meter (Routine)

namespace Sampler

variable (G : Sampler m q r s L W) (d : Nat → Nat)
    (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (X Y : Nat → Derived.Actors P bits m q)
    (A : Original P bits m σ r) (T : Tagged P bits m q σ r)

namespace Profile

open Lottery.Retry (hits mean_diff)
open Counting (Tickets)
open scoped ENNReal

variable (hd : ∀ z, 0 < d z)

namespace Shift

variable (only : Bool)

def Paired (v : Bool) (i : Nat) : Prop :=
  ∃ l, ∀ z ≥ l, ∀ k, 1 ≤ k → k ≤ q z+2 →
    ∃ (a : Nat) (π : Equiv.Perm (Tickets S m q h r z)) (E : Finset (Tickets S m q h r z)),
      z^i * charge (Fintype.card (Tickets S m q h r z)) (count s z) (tries d z) a E.card ≤
        Fintype.card (Tickets S m q h r z) * count s z ∧
      Matching.Respects (sizes G hh S f X only z k v) (sizes G hh S f X only z k (!v))
        (count s z) (d z) a π E

include hd in
theorem paired_iff (v : Bool) (i : Nat) :
    Paired G d hh S f X only v i ↔ At G d hh S f X only v i := by
  simp only [Paired,At,tries,Matching.fits_iff (Private.positive s _) (hd _)
    (curve_eq G hh S f X only _ _)]

end Shift

end Profile

end Sampler

end Proofs.BeeKEM.Security.Live.Phase.Private.Window
