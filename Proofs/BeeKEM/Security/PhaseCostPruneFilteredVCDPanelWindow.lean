module

public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredVCDPanelPopulation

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

abbrev Players (P : Nat → Suite) (bits m q : Nat → Nat) :=
  Nat → Nat → Derived.Actors P bits m q

def diagonal (A : Players P bits m q) (X : Drawers P m q h w) (j : Nat) : Pairs bits m q w :=
  fun z k ↦ runs hh K e f (A k j) X z k

noncomputable def window (r : Nat → Nat) (A : Players P bits m q)
    (B : Nat → Nat) (d : Nat) : Amount := fun z k ↦
  let a := cap (q z+1) k
  Randomize.avg (Private.count r) (fun j ↦ failure hh K e S f (A a j) B d) z k

def RareWindow (r : Nat → Nat) (A : Players P bits m q) : Prop :=
  ∃ i, ∀ d, UniformSmall (magnitude (window hh K e S f r A (budget i) d))

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
    {hh K e S f} (src : HeldOut.Exact X S) (pw : ∀ z, 0 < w z)
    (pm : PolyBound m) (pq : PolyBound q)

variable {A : Players P bits m q}
    (lim : ∀ z k, 1 ≤ k → k ≤ q z+2 → ∀ j : Fin (Private.count r z), ∀ t,
      Game.QueryBound (A k j.val z t) (q z+1))

include src lim

theorem window_eq (B : Nat → Nat) (d z k : Nat) (hk : 1 ≤ k) :
    window hh K e S f r A B d z k =
      Tally.portion (checkBoth r B d (diagonal hh K e f A X) z (cap (q z+1) k)) := by
  rw [portion_two]
  apply congrArg mean
  funext j
  let a := cap (q z+1) k
  exact exact_rate (generate (m z) (q z) (h z) (hh z) (K z) (e z))
    (S z) (f z) (A a j.val z) a (B z) _ (src z)
    (lim z a (cap_pos _ hk) (cap_le _ _) j)

include pw

theorem check_window (B : Nat → Nat) (d : Nat) :
    UniformSmall (magnitude (window hh K e S f r A B d)) ↔
      Risk.SmallCount q (checkBoth r B d (diagonal hh K e f A X)) := by
  rw [← Risk.count_iff _ (pos_both r bits m q (double B) pw d)]
  constructor
  · intro ok
    apply ok.mono
    intro z k hk
    rw [magnitude,magnitude,window_eq src lim B d z k hk]
    exact le_rfl
  intro ok
  apply ok.mono
  intro z k hk
  rw [magnitude,magnitude,window_eq src lim B d z k hk]
  exact le_rfl

include pm pq

theorem rareWindow_iff :
    RareWindow hh K e S f r A ↔
      Mixed r m q (fun j z k ↦ runs hh K e f (A k j) X z k) := by
  change _ ↔ Mixed r m q (diagonal hh K e f A X)
  constructor
  · rintro ⟨i,small⟩
    exact (testedAvg_iff pm pq pw).mp ⟨budget i,budget_poly i,
      fun d ↦ (check_window src pw lim _ d).mp (small d)⟩
  rintro ⟨B,E,pB,small,ok⟩
  obtain ⟨i,up⟩ := dominates pB
  refine ⟨i,fun d ↦ (check_window src pw lim _ d).mpr ?_⟩
  refine scaled (pos_pair r bits q pw) (pos_both r bits m q (double (budget i)) pw d)
    (draws_poly pm pq ((budget_poly i).add (budget_poly i)) d) small ?_
  intro z k hk le
  apply combined_scale
  intro j
  simp only [checkBoth,marked]
  obtain ⟨clear,spr⟩ := ok z k hk le j
  exact frequency d _ pw (E j.val) z k
    ⟨clear,fun s f inj h ↦ (spr s f inj h).trans (up z)⟩

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Panel
