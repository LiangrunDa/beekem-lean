module

public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredVCDPanelLaw

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Panel

open Wide Wide.Select Wide.Select.Common
open HeldOut (Trace)
open Pack (Feature)
open MeasureTheory IdealSecret SingleChallenge
open Batch.Path (Sources)
open Lottery.Retry (mean mean_const)
open Phase.Auto (Cuts)
open Residual (Amount magnitude)
open Oracle.RandomBits (SameTraining)

open Ordinary (Pairs Flags observation runs)
open Lottery.AddressSampler (finite)
open Pack.Keyed (Policy)
open Pack (Online)
open ByKey (Audit)

variable {P : Nat → Suite} {bits m q w B h r : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z))
    (e : ∀ z, (P z).SK ↪ Bits (bits z)) (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    {X : Drawers P m q h w}

noncomputable def failure (A : Derived.Actors P bits m q) (B : Nat → Nat) (d : Nat) : Amount :=
  Cap.amount q fun z k ↦ probability (generate (m z) (q z) (h z) (hh z) (K z) (e z))
    (S z) (f z) (A z) k (B z) (draws m q (double B) d z)

def Rare (A : Derived.Actors P bits m q) : Prop :=
  ∃ i, ∀ d, UniformSmall (magnitude (failure hh K e S f A (budget i) d))

def RareAvg (r : Nat → Nat) (A : Nat → Derived.Actors P bits m q) : Prop :=
  ∃ i, ∀ d, UniformSmall (magnitude (Randomize.avg (Private.count r)
    (fun j ↦ failure hh K e S f (A j) (budget i) d)))

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
    {hh K e S f} (src : HeldOut.Exact X S) (pw : ∀ z, 0 < w z)
    (pm : PolyBound m) (pq : PolyBound q)

section Fixed

variable {A : Derived.Actors P bits m q} (lim : ∀ z t, Game.QueryBound (A z t) (q z+1))

include src lim

theorem failure_eq (B : Nat → Nat) (d : Nat) :
    failure hh K e S f A B d =
      Cap.amount q (fun z k ↦ Tally.portion (check B d (runs hh K e f A X) z k)) := by
  funext z k
  exact exact_rate (generate (m z) (q z) (h z) (hh z) (K z) (e z))
    (S z) (f z) (A z) (cap (q z+1) k) (B z) _ (src z) (lim z)

include pw

theorem check_exact (B : Nat → Nat) (d : Nat) :
    UniformSmall (magnitude (failure hh K e S f A B d)) ↔
      Risk.SmallCount q (check B d (runs hh K e f A X)) := by
  rw [failure_eq src lim B d]
  exact Risk.count_iff _ (positive bits q m (double B) pw d)

include pm pq

theorem rare_iff : Rare hh K e S f A ↔ Scope m q (runs hh K e f A X) := by
  constructor
  · rintro ⟨i,small⟩
    exact (tested_iff pm pq pw).mp ⟨budget i,budget_poly i,
      fun d ↦ (check_exact src pw lim _ d).mp (small d)⟩
  rintro ⟨B,pB,E,small,ok⟩
  obtain ⟨i,up⟩ := dominates pB
  refine ⟨i,fun d ↦ (check_exact src pw lim _ d).mpr ?_⟩
  refine scaled (Ordinary.positive bits q pw) (positive bits q m (double (budget i)) pw d)
    (draws_poly pm pq ((budget_poly i).add (budget_poly i)) d) small ?_
  intro z k hk le
  obtain ⟨clear,spr⟩ := ok z k hk le
  exact frequency d _ pw E z k ⟨clear,fun s f inj h ↦ (spr s f inj h).trans (up z)⟩

end Fixed

section Mixed

variable {A : Nat → Derived.Actors P bits m q}
    (lim : ∀ j z t, Game.QueryBound (A j z t) (q z+1))

include src lim

theorem failure_avg_eq (r B : Nat → Nat) (d : Nat) :
    Randomize.avg (Private.count r) (fun j ↦ failure hh K e S f (A j) B d) =
      Cap.amount q (fun z k ↦ Tally.portion
        (checkBoth r B d (fun j ↦ runs hh K e f (A j) X) z k)) := by
  funext z k
  rw [Cap.amount,portion_two]
  apply congrArg mean
  funext j
  exact congrFun (congrFun (failure_eq (hh := hh) (K := K) (e := e) (f := f)
    src (lim j.val) B d) z) k

include pw

theorem check_both (r B : Nat → Nat) (d : Nat) :
    UniformSmall (magnitude (Randomize.avg (Private.count r)
      (fun j ↦ failure hh K e S f (A j) B d))) ↔
      Risk.SmallCount q (checkBoth r B d (fun j ↦ runs hh K e f (A j) X)) := by
  rw [failure_avg_eq src lim r B d]
  exact Risk.count_iff _ (pos_both r bits m q (double B) pw d)

include pm pq

theorem rareAvg_iff :
    RareAvg hh K e S f r A ↔ Mixed r m q (fun j ↦ runs hh K e f (A j) X) := by
  constructor
  · rintro ⟨i,small⟩
    exact (testedAvg_iff pm pq pw).mp ⟨budget i,budget_poly i,
      fun d ↦ (check_both src pw lim _ _ d).mp (small d)⟩
  rintro ⟨B,E,pB,small,ok⟩
  obtain ⟨i,up⟩ := dominates pB
  refine ⟨i,fun d ↦ (check_both src pw lim _ _ d).mpr ?_⟩
  refine scaled (pos_pair r bits q pw) (pos_both r bits m q (double (budget i)) pw d)
    (draws_poly pm pq ((budget_poly i).add (budget_poly i)) d) small ?_
  intro z k hk le
  apply combined_scale
  intro j
  simp only [checkBoth,marked]
  obtain ⟨clear,spr⟩ := ok z k hk le j
  exact frequency d _ pw (E j.val) z k
    ⟨clear,fun s f inj h ↦ (spr s f inj h).trans (up z)⟩

end Mixed

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Panel
