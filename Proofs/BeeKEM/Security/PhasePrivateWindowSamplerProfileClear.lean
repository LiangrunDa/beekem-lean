module

public import Proofs.BeeKEM.Security.PhasePrivateWindowSamplerProfileMain
public import Proofs.BeeKEM.Security.PhasePrivateCount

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

open Tally (distance margin portion)

def keeps (z k : Nat) (b : Bool) (u : Tickets S m q h r z) :=
  if Private.direct S hh f X r z k b u then count s z else total G hh S f X z k b u

def cleared (z k a : Nat) (b : Bool) (u : Tickets S m q h r z) :=
  marked G hh S f X z k a b u &&
    Filtered.possible (q z) k (Ordinary.table S hh f (X u.1.val) z k u.2 b)

theorem cleared_eq (z k a : Nat) (lt : a < count s z) :
    cleared G hh S f X z k a = (fun b ↦ below (keeps G hh S f X z k b) a) := by
  funext b u
  have eq := congrFun (congrFun (marked_eq G hh S f X z k a lt) b) u
  have loss : Private.direct S hh f X r z k b u =
      Filtered.missed (q z) k (Ordinary.table S hh f (X u.1.val) z k u.2 b) := rfl
  have curr : below (keeps G hh S f X z k b) a u =
      if Private.direct S hh f X r z k b u then false else below (total G hh S f X z k b) a u := by
    split <;> rename_i h <;> simp [below,keeps,h,not_le.mpr lt]
  rw [cleared,curr,loss,Filtered.missed,← eq]
  simp only [marked]
  cases verdict k (Ordinary.table S hh f (X u.1.val) z k u.2 b) <;>
    cases Filtered.possible (q z) k (Ordinary.table S hh f (X u.1.val) z k u.2 b) <;> simp

theorem no_hits (z k : Nat) (b : Bool) (u : Tickets S m q h r z)
    (lost : Private.direct S hh f X r z k b u = true) : total G hh S f X z k b u = 0 := by
  let t := Ordinary.table S hh f (X u.1.val) z k u.2 b
  change Filtered.missed (q z) k t = true at lost
  rw [Filtered.missed,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true] at lost
  have p : ∀ i, trials G hh S f X z k b u i = false := by
    intro i
    change (!verdict k t || G.probe z u.1 k t i) = false
    rw [lost.1,Bool.not_true,Bool.false_or,← Bool.not_eq_true,probe_iff]
    rintro ⟨a,hit⟩
    exact lost.2 (Common.clear_iff.mpr ⟨_,hit⟩)
  simp [total,hits,p]

end Profile

end Sampler

end Proofs.BeeKEM.Security.Live.Phase.Private.Window
