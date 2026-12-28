module

public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredVCDPanelWindow
public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredVCDTrainingUniform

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

namespace Meter

open Cost (Tick)
open Learning.Meter (TraceCode)
open Training.Meter (arrays)

variable {bits m q w r : Nat → Nat} {Y : Pairs bits m q w}

def repeats (m q : Nat → Nat) (i d : Nat) :=
  draws m q (double (budget i)) d

abbrev Key (bits m q w : Nat → Nat) (i d z : Nat) :=
  Tickets bits m q w (double (budget i)) d z

def init (bits q : Nat → Nat) (z : Nat) : Seeds bits q (fun _ ↦ 1) z :=
  ⟨0,Nat.mul_pos Nat.zero_lt_one (Nat.two_pow_pos _)⟩

def run (V : TraceCode (Training.Meter.records Y)) (pw : ∀ z, 0 < w z) (i d z k : Nat)
    (s : Key bits m q w i d z) : Tick Bool :=
  let a := Ideal.clamp (q z+2) k
  let t := V.gather (width_pos bits q pw) (repeats m q i d) z a.value (init bits q z) s
  let check := verify (q z) a.value (budget i z) t.value
  ⟨!check.value,a.steps+t.steps+check.steps+5⟩

theorem run_value (V : TraceCode (Training.Meter.records Y)) (pw : ∀ z, 0 < w z) (i d z k : Nat)
    (s : Key bits m q w i d z) :
    (run V pw i d z k s).value = check (budget i) d Y z (cap (q z+1) k) s := by
  have e := V.gather_value (width_pos bits q pw) (repeats m q i d)
    z (cap (q z+1) k) (init bits q z) s
  have eq : (Ideal.clamp (q z+2) k).value = cap (q z+1) k := Ideal.clamp_value _ _
  simp only [run,eq,e]
  rfl

def priceAll (m q n B p : Nat) := 3*(q+2)+1+p+price m q n B+5

theorem run_steps (V : TraceCode (Training.Meter.records Y)) (pw : ∀ z, 0 < w z) (i d z k : Nat)
    (s : Key bits m q w i d z) {p : Nat}
    (fee : let t := V.gather (width_pos bits q pw) (repeats m q i d) z (cap (q z+1) k) (init bits q z) s
           t.steps ≤ p ∧ TraceCode.Sized (q z) t.value) :
    (run V pw i d z k s).steps ≤
      priceAll (m z) (q z) (repeats m q i d z) (budget i z) p := by
  have eq : (Ideal.clamp (q z+2) k).value = cap (q z+1) k := Ideal.clamp_value _ _
  simp only [run,eq]
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Ideal.clamp_steps _ _) fee.1)
    (verify_steps _ _ _ _ fee.2)) _

variable (pm : PolyBound m) (pq : PolyBound q) (pw : ∀ z, 0 < w z)

include pm pq

theorem work_poly {p : Nat → Nat} (pp : PolyBound p) (i d : Nat) :
    PolyBound (fun z ↦ priceAll (m z) (q z) (repeats m q i d z) (budget i z) (p z)) :=
  (((((PolyBound.const 3).mul (pq.add (PolyBound.const 2))).add (PolyBound.const 1)).add pp).add
    (check_poly pm pq (budget_poly i) d)).add (PolyBound.const 5)

theorem repeats_poly (i d : Nat) : PolyBound (repeats m q i d) :=
  draws_poly pm pq ((budget_poly i).add (budget_poly i)) d

theorem short (pb : PolyBound bits) (sw : Lottery.Short w) (i d : Nat) :
    Lottery.Short (Learning.size (widthOf bits q w) (repeats m q i d)) :=
  Learning.Meter.short_size (Learning.Meter.width_short pb pq sw) (repeats_poly pm pq i d)

theorem fast (V : TraceCode (Training.Meter.records Y)) (ok : V.price) (i d : Nat) :
    ∃ v, PolyBound v ∧ ∀ z k, 1 ≤ k → ∀ s, (run V pw i d z k s).steps ≤ v z := by
  obtain ⟨p,pp,fee⟩ := V.gather_fast (width_pos bits q pw) (repeats_poly pm pq i d) ok
  exact ⟨_,work_poly pm pq pp i d,fun z k hk s ↦
    run_steps V pw i d z k s (fee z _ (cap_pos _ hk) _ s)⟩

theorem uniform {Y : Nat → Pairs bits m q w} (V : ∀ j, TraceCode (Training.Meter.records (Y j)))
    (ok : Training.Meter.Bounded V) (i d : Nat) :
    ∃ v, PolyBound v ∧ ∀ j z k, 1 ≤ k → ∀ s, (run (V j) pw i d z k s).steps ≤ v z := by
  obtain ⟨p,pp,fee⟩ := arrays V pw (repeats_poly pm pq i d) ok
  exact ⟨_,work_poly pm pq pp i d,fun j z k hk s ↦
    run_steps (V j) pw i d z k s (fee j z _ (cap_pos _ hk) _ s)⟩

end Meter

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Panel
