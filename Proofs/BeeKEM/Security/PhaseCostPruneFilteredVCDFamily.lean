module

public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredVCDMeter

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD

open Wide Wide.Select Wide.Select.Common
open HeldOut (Trace)
open Pack (Feature)
open MeasureTheory IdealSecret SingleChallenge
open Batch.Path (Sources)
open Lottery.Retry (mean mean_const)
open Phase.Auto (Cuts)
open Residual (Amount magnitude)
open Oracle.RandomBits (SameTraining)

def budget (i z : Nat) := (z+2)^i

theorem budget_poly (i : Nat) : PolyBound (budget i) :=
  Many.Meter.pow_poly ((show PolyBound (fun z ↦ z) from ⟨1,0,fun z _ ↦ (pow_one z).symm.le⟩).add
    (PolyBound.const 2)) i

theorem dominates {f : Nat → Nat} (ok : PolyBound f) : ∃ i, ∀ z, f z ≤ budget i z := by
  obtain ⟨c,l,h⟩ := ok
  let r := ∑ i ∈ Finset.range l, f i
  refine ⟨c+r,fun z ↦ ?_⟩
  by_cases hz : l ≤ z
  · exact (h z hz).trans ((Nat.pow_le_pow_left (by omega : z ≤ z+2) c).trans
      (Nat.pow_le_pow_right (by omega : 0 < z+2) (Nat.le_add_right _ _)))
  have small : f z ≤ r :=
    Finset.single_le_sum (f := f) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  exact (small.trans (Nat.lt_two_pow_self (n := r)).le).trans
    ((Nat.pow_le_pow_left (by omega : 2 ≤ z+2) r).trans
      (Nat.pow_le_pow_right (by omega : 0 < z+2) (Nat.le_add_left _ _)))

def rates (i z : Nat) := budget i z + budget i z

theorem positive (i z : Nat) : 0 < rates i z := by unfold rates budget; positivity

theorem rates_poly (i : Nat) : PolyBound (rates i) := (budget_poly i).add (budget_poly i)

def choices (m q : Nat → Nat) (d : Nat) (z : Nat) := bound (m z+1+(q z+1)) d

theorem choices_poly {m q : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q) (d : Nat) :
    PolyBound (choices m q d) :=
  (PolyBound.const (d+1)).mul
    (Many.Meter.pow_poly ((Joint.Meter.Color.width_poly pm pq).add (PolyBound.const 1)) d)

theorem Cover.mono {m q k W B C : Nat} {F : Feature m q W} {xs : Set (Trace m)}
    (ok : Cover F k B xs) (le : B ≤ C) : Cover F k C xs := by
  obtain ⟨yes,R,split,h⟩ := ok
  exact ⟨yes,R,split,fun b ↦ (h b).mono le⟩

variable {P : Nat → Suite} {bits m q N B W h : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable (J : Cuts q N) (hh : ∀ z, 0 < h z)
    (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z)) (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q)
    (F : Fields bits m q N W)

def task (B : Nat → Nat) : Tasks.Task bits m q N :=
  fun z k u xs ↦ Cover (F z k u) k (B z) xs

def tests (d : Nat) : Tasks.Task bits m q N :=
  fun z k u xs ↦ Limited (F z k u) k d xs

def Learnable : Prop :=
  ∃ B err, PolyBound B ∧ UniformSmall (magnitude err) ∧
    Tasks.Supported J hh K e S f A (task F B) err

def Full (d : Nat) : Prop := Tasks.Full J hh K e f A (tests F d)

variable {J hh K e S f A F} {err : Amount} {d : Nat}

theorem lift {T G : Tasks.Task bits m q N}
    (ok : Tasks.Supported J hh K e S f A T err) (imp : ∀ z k u xs, T z k u xs → G z k u xs) :
    Tasks.Supported J hh K e S f A G err := by
  intro z k hk upper
  obtain ⟨b,a,small⟩ := ok z k hk upper
  refine ⟨b,fun u ↦ ?_,small⟩
  obtain ⟨xs,good,rare⟩ := a u
  exact ⟨xs,imp z k u xs good,rare⟩

theorem learnable (pm : PolyBound m) (pq : PolyBound q)
    (ok : Tasks.Supported J hh K e S f A (tests F d) err)
    (rare : UniformSmall (magnitude err)) : Learnable J hh K e S f A F :=
  ⟨_,err,choices_poly pm pq d,rare,lift ok (fun _ _ _ _ h ↦ Limited.cover h)⟩

theorem Full.learnable (pm : PolyBound m) (pq : PolyBound q) (ok : Full J hh K e f A F d) :
    Learnable J hh K e S f A F :=
  VCD.learnable pm pq (Tasks.Full.supported ok) Teach.no_exceptions

theorem Learnable.rounds (ok : Learnable J hh K e S f A F) :
    ∃ i err, UniformSmall (magnitude err) ∧
      Rounds.Supported J hh K e S f A F (Meter.actions F) (rates i) err := by
  obtain ⟨_,err,poly,rare,support⟩ := ok
  obtain ⟨i,le⟩ := dominates poly
  refine ⟨i,err,rare,?_⟩
  exact lift support (fun z _ _ _ h ↦ ((show Cover _ _ _ _ from h).mono (le z)).good)

variable (V : Programs F) (pm : PolyBound m) (pq : PolyBound q)
    (pW : PolyBound W) (ready : Greedy.Meter.Ready V)

def base : FixedCoins.Algorithms Nat bits m q N :=
  fun i ↦ Rounds.base (Meter.software V) (positive i) pm pq (rates_poly i) pW
    (Meter.fast pm pq pW.clog_two ready) ()

def directory : FixedCoins.Algorithms Nat bits m q N :=
  Filtered.Meter.wrap pm pq (base V pm pq pW ready)

omit [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins] in

theorem sameTraining (i d : Nat) :
    SameTraining ((directory V pm pq pW ready) i d).plan J P h :=
  Rounds.sameTraining (Meter.software V) (positive i) pm pq (rates_poly i) pW
    (Meter.fast pm pq pW.clog_two ready) () d

variable (lim : ∀ z a, Game.QueryBound (A z a) (q z+1))
include lim

theorem Learnable.adequate (ok : Learnable J hh K e S f A F) :
    Adequate (base V pm pq pW ready) J hh K e S f A := by
  obtain ⟨i,_,rare,ok⟩ := ok.rounds
  exact fun d ↦ ⟨i,_,Cap.rare q rare,ok.attains lim (positive i) d⟩

theorem Full.adequate (ok : Full J hh K e f A F d) :
    Adequate (base V pm pq pW ready) J hh K e S f A :=
  Learnable.adequate V pm pq pW ready lim (ok.learnable pm pq)

theorem of_supported (ok : Tasks.Supported J hh K e S f A (tests F d) err)
    (rare : UniformSmall (magnitude err)) : Adequate (base V pm pq pW ready) J hh K e S f A :=
  Learnable.adequate V pm pq pW ready lim (learnable pm pq ok rare)

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD
