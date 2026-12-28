module

public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredVCDPanelMeter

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

variable {bits m q w r : Nat → Nat}

def double (B : Nat → Nat) := fun z ↦ B z+B z

def check (B : Nat → Nat) (d : Nat) (Y : Pairs bits m q w)
    (z k : Nat) (s : Tickets bits m q w (double B) d z) : Bool :=
  !(Meter.verify (q z) k (B z) (list (logs Y z k) s)).value

def checkBoth (r B : Nat → Nat) (d : Nat) (Y : Nat → Pairs bits m q w)
    (z k : Nat) (a : Both r bits m q w (double B) d z) : Bool :=
  check B d (Y a.1.val) z k a.2

def Tested (m q : Nat → Nat) (Y : Pairs bits m q w) : Prop :=
  ∃ B, PolyBound B ∧ ∀ d, Risk.SmallCount q (check B d Y)

def TestedAvg (r m q : Nat → Nat) (Y : Nat → Pairs bits m q w) : Prop :=
  ∃ B, PolyBound B ∧ ∀ d, Risk.SmallCount q (checkBoth r B d Y)

theorem mono {U : Nat → Type} [∀ z, Fintype (U z)]
    {E F : ∀ z, Nat → U z → Bool} (small : Risk.SmallCount q E)
    (sub : ∀ z k s, E z k s = false → F z k s = false) : Risk.SmallCount q F := by
  intro d
  obtain ⟨t,ok⟩ := small d
  refine ⟨t,fun z hz k hk le ↦ le_trans ?_ (ok z hz k hk le)⟩
  apply Nat.mul_le_mul_left
  apply Finset.card_le_card
  intro s hs
  obtain ⟨mem,on⟩ := Finset.mem_filter.mp hs
  exact Finset.mem_filter.mpr ⟨mem,Bool.eq_true_of_not_eq_false
    (fun e ↦ Bool.noConfusion (on.symm.trans (sub z k s e)))⟩

theorem supports (B : Nat → Nat) (d : Nat) (Y : Pairs bits m q w) (z k : Nat)
    (s : Tickets bits m q w (double B) d z)
    (off : check B d Y z k s = false) : reject (double B) d Y z k s = false := by
  rw [check,Bool.not_eq_false',Meter.verify_value] at off
  exact bad_iff.mpr (over off)

theorem frequency {B : Nat → Nat} (d : Nat) (Y : Pairs bits m q w)
    (pw : ∀ z, 0 < w z) (E : Flags bits q w) (z k : Nat)
    (good : Clear (q z) k (Ideal.pool (Y z k) (E z k)) ∧
      sparse (observation (m z) (q z)) k (Ideal.pool (Y z k) (E z k)) (B z)) :
    Tally.portion (check B d Y z k) ≤
      draws m q (double B) d z * Tally.portion (E z k) := by
  have h := bad_le (width_pos bits q pw z) (draws m q (double B) d z) good.1 good.2
  refine le_trans ?_ h
  unfold Tally.portion
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro s hs
  obtain ⟨mem,on⟩ := Finset.mem_filter.mp hs
  refine Finset.mem_filter.mpr ⟨mem,Bool.eq_true_of_not_eq_false fun h ↦ ?_⟩
  rw [check,Bool.not_eq_true',Meter.verify_value] at on
  exact Bool.noConfusion (on.symm.trans (under (bad_iff.mp h)))

variable (pm : PolyBound m) (pq : PolyBound q) (pw : ∀ z, 0 < w z)

include pm pq pw

theorem tested_iff {Y : Pairs bits m q w} :
    Tested m q Y ↔ Scope m q Y := by
  constructor
  · rintro ⟨B,pB,small⟩
    exact (checks_iff pm pq pw).mp ⟨double B,pB.add pB,
      fun d ↦ mono (small d) (supports B d Y)⟩
  rintro ⟨B,pB,E,small,ok⟩
  refine ⟨B,pB,fun d ↦ scaled (Ordinary.positive bits q pw) (positive bits q m (double B) pw d)
    (draws_poly pm pq (pB.add pB) d) small ?_⟩
  intro z k hk up
  exact frequency d Y pw E z k (ok z k hk up)

theorem testedAvg_iff {Y : Nat → Pairs bits m q w} :
    TestedAvg r m q Y ↔ Mixed r m q Y := by
  constructor
  · rintro ⟨B,pB,small⟩
    refine (averaged_iff pm pq pw).mp ⟨double B,pB.add pB,fun d ↦ mono (small d) ?_⟩
    intro z k s
    exact supports B d (Y s.1.val) z k s.2
  rintro ⟨B,E,pB,small,ok⟩
  refine ⟨B,pB,fun d ↦ scaled (pos_pair r bits q pw) (pos_both r bits m q (double B) pw d)
    (draws_poly pm pq (pB.add pB) d) small ?_⟩
  intro z k hk up
  apply combined_scale
  intro j
  simp only [checkBoth,marked]
  exact frequency d (Y j.val) pw (E j.val) z k (ok z k hk up j)

omit pw in
theorem check_poly {B : Nat → Nat} (pB : PolyBound B) (d : Nat) :
    PolyBound (fun z ↦ Meter.price (m z) (q z) (draws m q (double B) d z) (B z)) :=
  Meter.price_poly pm pq (draws_poly pm pq (pB.add pB) d) pB

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Panel
