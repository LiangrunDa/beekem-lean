module

public import Proofs.BeeKEM.Security.PhasePrivateWindowSamplerProfileTest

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

def trials (z k : Nat) (b : Bool) (u : Tickets S m q h r z) :=
  let t := Ordinary.table S hh f (X u.1.val) z k u.2 b
  test k t (G.probe z u.1 k t)

def total (z k : Nat) (b : Bool) (u : Tickets S m q h r z) :=
  (hits (trials G hh S f X z k b u)).card

def marked (z k a : Nat) (b : Bool) (u : Tickets S m q h r z) :=
  let t := Ordinary.table S hh f (X u.1.val) z k u.2 b
  verdict k t && decide ((hits (G.probe z u.1 k t)).card ≤ a)

theorem marked_eq (z k a : Nat) (lt : a < count s z) :
    marked G hh S f X z k a = (fun b ↦ below (total G hh S f X z k b) a) := by
  funext b u
  apply Bool.eq_iff_iff.mpr
  simp only [marked,below,Bool.and_eq_true,decide_eq_true_eq]
  rw [total,trials,low_iff _ _ _ lt]
  simp only [Game.Accept,verdict,Bool.and_eq_true,Cost.check_iff]

noncomputable def remainder : Amount :=
  Cap.amount q fun z k ↦ diff (fun b ↦
    average (survival (count s z) (tries d z)) (total G hh S f X z k b))

noncomputable def discrepancy : Amount :=
  Cap.amount q fun z k ↦ gap (total G hh S f X z k) (count s z) (d z)

include hd in
theorem transfer {α : Nat → Type} [∀ z, Fintype (α z)] (s q : Nat → Nat)
    (U : ∀ z, Nat → Bool → α z → Nat) :
    UpTo (magnitude (Cap.amount q (fun z k ↦ diff (fun b ↦
      average (survival (count s z) (tries d z)) (U z k b)))))
      (magnitude (Cap.amount q (fun z k ↦ gap (U z k) (count s z) (d z)))) := by
  refine ⟨fun z _ ↦ ENNReal.ofReal (1/(2:ℝ)^(z+1)),
    ⟨_,Lottery.Retry.exponential,fun _ _ _ ↦ le_rfl⟩,fun z k _ ↦ ?_⟩
  have le := bounded (U z (clipped q z k)) (Private.positive s z) (hd z) (z+1)
  apply (ENNReal.ofReal_le_ofReal le).trans
  exact ENNReal.ofReal_add_le.trans
    (add_le_add (ENNReal.ofReal_le_ofReal (le_abs_self _)) le_rfl)

include hd in
theorem bound : UpTo (magnitude (remainder G d hh S f X))
    (magnitude (discrepancy G d hh S f X)) :=
  transfer d hd s q (total G hh S f X)

end Profile

end Sampler

end Proofs.BeeKEM.Security.Live.Phase.Private.Window
