module

public import Proofs.BeeKEM.Security.PhasePrivateWindowSamplerCounted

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

open Lottery.Retry (hits Dense)
open Counting.Moment (Weight high Bound Tail)

namespace Moment

def threshold (i z : Nat) := (z+1)^i

theorem threshold_poly (i : Nat) : PolyBound (threshold i) :=
  Many.Meter.pow_poly ((show PolyBound (fun z ↦ z) from ⟨1,0,by simp⟩).add (PolyBound.const 1)) i

theorem threshold_pos (i z : Nat) : 0 < threshold i z := pow_pos (Nat.succ_pos z) _

def Adequate := ∀ i, ∃ b, Counting.At hh S f X (G.low (threshold b)) i

theorem of_bound {c : Nat} (h : Bound q (G.cost hh S f X) c) :
    Adequate G hh S f X := by
  intro i
  refine ⟨c+i,Counting.Moment.at_precision _ _ h i _ ?_⟩
  intro z k u low
  let p := G.probe z u.1 k (Counting.record hh S f X r z k u)
  apply (high_inverse (show 0 < count s z by unfold count; positivity) p _).mpr
  intro den
  apply (G.low_iff _ _ _ _ _).mp low
  exact den.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ z) _))

theorem of_tail {c : Nat} (h : Tail q (G.cost hh S f X) c) :
    Adequate G hh S f X := of_bound _ _ _ _ _ (Counting.Moment.bounded _ _ h)

variable (ps : PolyBound s) (pL : PolyBound L) (ready : G.Fast)

def options (i : Nat) {unit : Nat → Nat} (pu : PolyBound unit) : Options m q r :=
  ⟨s,L,W,threshold i,unit,G,threshold_pos i,threshold_poly i,ps,pu,pL,ready⟩

def extra (s : Nat → Nat) (i : Nat) := budget s (threshold i)

end Moment

end Sampler

end Proofs.BeeKEM.Security.Live.Phase.Private.Window
