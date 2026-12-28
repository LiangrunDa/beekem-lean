module

public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredVCDTrainingCompile

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Meter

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

open Wide.Select.Meter (Actor)
open Wide.Select.Meter.Actor (DerivedCode FlexPrice originals)
open Learning.Meter (TraceCode TapeCode Primitive every_valid)
open Lottery (RawPolicy FlexPolicy Short)
open Cost (Tick ViewBound)
open BatchFit.Meter (Codes Fast)
open Pack.Keyed.Meter (Routine)
open Pack.Meter (Slicer)
open Randomize.Meter (RawGenerators RawFast FlexGenerators FlexFast)

section Cap

variable {P : Suite} {m q h B : Nat}
    (D : Nat → Policy P m q h B) (make : ∀ k, Tick (Routine (D k))) (k : Nat)

def clipped : Tick (Routine (D (cap (q+1) k))) :=
  let a := Ideal.clamp (q+2) k
  let v := make a.value
  let eq : a.value = cap (q+1) k := Ideal.clamp_value (q+2) k
  ⟨eq ▸ v.value,a.steps+v.steps+2⟩

theorem clipped_within {p : Nat} (hk : 1 ≤ k)
    (fast : ∀ j, 1 ≤ j → (make j).steps ≤ p ∧ (make j).value.Within p) :
    (clipped D make k).steps ≤ 3*(q+2)+1+p+2 ∧
      (clipped D make k).value.Within (3*(q+2)+1+p+2) := by
  have eq : (Ideal.clamp (q+2) k).value = cap (q+1) k := Ideal.clamp_value _ _
  have le : p ≤ 3*(q+2)+1+p+2 := by omega
  have a := fast _ (cap_pos (q+1) hk)
  constructor
  · apply Nat.add_le_add_right _ 2
    exact Nat.add_le_add (Ideal.clamp_steps _ _) ((congrArg (fun j ↦ (make j).steps) eq).le.trans a.1)
  have same : (clipped D make k).value = (make (cap (q+1) k)).value := by
    unfold clipped
    exact Eq.recOn (motive := fun b eq ↦
      (eq ▸ (make (Ideal.clamp (q+2) k).value).value : Routine (D b)) = (make b).value) eq rfl
  rw [same]
  exact ⟨fun s xs l v ↦ (a.2.slice s xs l v).trans le,
    fun u j ↦ (a.2.use u j).trans le,
    fun i u x ↦ (a.2.initial i u x).trans le,
    fun i s x y xs l v ↦ (a.2.read i s x y xs l v).trans le⟩

end Cap

variable {bits m q h B W w t : Nat → Nat}
    {C : Choices m q B W} {Y : Pairs bits m q w}
    (P : Nat → Suite) (h : Nat → Nat) (U : Codes (extend bits C))
    (V : TraceCode (records Y)) (pw : ∀ z, 0 < w z) (t : Nat → Nat)

theorem gather_eq (z a : Nat) (d : Seeds bits q (fun _ ↦ 1) z)
    (i : Fin (widthOf bits q w z ^ t z)) :
    (V.gather (width_pos bits q pw) t z a d i).value =
      fun j ↦ logs Y z a (Learning.select (width_pos bits q pw z) (t z) i.val j) := by
  rw [V.gather_value,select_eq (width_pos bits q pw z) i]
  rfl

def raw : RawGenerators (size (widthOf bits q w) t) (fit P h C Y pw t) :=
  fun z k i d ↦
    let positive := width_pos bits q pw
    let F := fun a ↦ train (C z a) a (logs Y z a) (P z) (h z) (positive z) (t z) i.val
    clipped F (fun a ↦ compile (P z) (h z) a (U z a d)
      (V.gather positive t z a d i) (gather_eq V pw t z a d i)) k

def flex : FlexGenerators (size (widthOf bits q w) t)
    (fun i ↦ ByKey.lift (fit P h C Y pw t i)) :=
  Randomize.Meter.lifted (raw P h U V pw t)

variable (pm : PolyBound m) (pq : PolyBound q) (pt : PolyBound t) (pB : PolyBound B)
    (pW : Short W) (cheap : Fast U) (ready : V.price)

include pm pq pt pB pW cheap ready

theorem raw_fast : RawFast (raw P h U V pw t) := by
  obtain ⟨p,pp,charged⟩ := cheap _ pt
  obtain ⟨b,pb,fee⟩ := V.gather_fast (width_pos bits q pw) pt ready
  have log := ((PolyBound.const 3).mul (pq.add (PolyBound.const 2))).add (PolyBound.const 1)
  refine ⟨_,(log.add (price_poly pm pq pt pB pW pp pb)).add (PolyBound.const 2),?_⟩
  intro z k hk i d
  apply clipped_within _ _ _ hk
  intro a ha
  obtain ⟨load,small⟩ := charged z a ha d
  obtain ⟨cost,len⟩ := fee z a ha d i
  exact ⟨compile_steps _ _ _ _ _ _ load small cost len,compile_within _ _ _ _ _ _ small _⟩

theorem flex_fast : FlexFast (flex P h U V pw t) :=
  Randomize.Meter.lifted_fast _ (raw_fast P h U V pw t pm pq pt pB pW cheap ready)

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Meter
