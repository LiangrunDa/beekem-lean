module

public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredVCDClocks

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

variable {P : Nat → Suite} {bits m q N B W h : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable (J : Cuts q N) (hh : ∀ z, 0 < h z)
    (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z)) (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q)
    (F : Fields bits m q N W)

def histories (B : Nat → Nat) : Tasks.Task bits m q N :=
  fun z k u xs ↦ Profiles (F z k u) k (B z) xs

def intervals (L : Nat → Nat) (d : Nat) (r : Nat → Nat) : Tasks.Task bits m q N :=
  fun z k u xs ↦ Clear (q z) k xs ∧ ∃ b, Windows (F z k u) k (L z) d (r z) b xs

def Fits : Prop :=
  ∃ B err, PolyBound B ∧ UniformSmall (magnitude err) ∧
    Tasks.Supported J hh K e S f A (histories F B) err

variable {J hh K e S f A F} {err : Amount} {d : Nat} {L r : Nat → Nat}

theorem Fits.rounds (ok : Fits J hh K e S f A F) :
    ∃ i err, UniformSmall (magnitude err) ∧
      Rounds.Supported J hh K e S f A F (Meter.actions F) (rates i) err := by
  obtain ⟨_,err,poly,rare,support⟩ := ok
  obtain ⟨i,le⟩ := dominates poly
  refine ⟨i,err,rare,?_⟩
  exact lift support (fun z _ _ _ h ↦ ((show Profiles _ _ _ _ from h).mono (le z)).good)

theorem price_poly {w : Nat → Nat} (pL : PolyBound L) (pw : PolyBound w) (d : Nat) :
    PolyBound (fun z ↦ price (L z) d (w z)) :=
  pL.mul (Many.Meter.pow_poly (pw.add (PolyBound.const 1)) d)

theorem windows_poly (pm : PolyBound m) (pq : PolyBound q) (pL : PolyBound L)
    (pr : PolyBound r) (d : Nat) :
    PolyBound (fun z ↦ windowsPrice (m z) (q z) (L z) d (r z)) :=
  price_poly pL ((Joint.Meter.Color.width_poly pm pq).mul (pr.mul (PolyBound.const 2))) d

theorem fits (pm : PolyBound m) (pq : PolyBound q) (pL : PolyBound L) (pr : PolyBound r)
    (ok : Tasks.Supported J hh K e S f A (intervals F L d r) err)
    (rare : UniformSmall (magnitude err)) : Fits J hh K e S f A F := by
  refine ⟨_,err,windows_poly pm pq pL pr d,rare,lift ok ?_⟩
  rintro z k u xs ⟨yes,_,win⟩
  exact win.profiles yes

variable (V : Programs F) (pm : PolyBound m) (pq : PolyBound q)
    (pW : PolyBound W) (ready : Greedy.Meter.Ready V)
    (lim : ∀ z a, Game.QueryBound (A z a) (q z+1))
include lim

theorem Fits.adequate (ok : Fits J hh K e S f A F) :
    Adequate (base V pm pq pW ready) J hh K e S f A := by
  obtain ⟨i,_,rare,ok⟩ := ok.rounds
  exact fun d ↦ ⟨i,_,Cap.rare q rare,ok.attains lim (positive i) d⟩

theorem of_intervals (pL : PolyBound L) (pr : PolyBound r)
    (ok : Tasks.Full J hh K e f A (intervals F L d r)) :
    Adequate (base V pm pq pW ready) J hh K e S f A :=
  Fits.adequate V pm pq pW ready lim
    (fits pm pq pL pr (Tasks.Full.supported ok) Teach.no_exceptions)

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD
