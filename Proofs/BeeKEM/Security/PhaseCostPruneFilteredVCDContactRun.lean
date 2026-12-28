module

public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredVCDContactMeter
public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredVCDPanelCharge

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Panel.Contact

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

def repeats (m q : Nat → Nat) (i d z : Nat) :=
  total (probes (m z) (q z) d z) (budget i z)

abbrev Key (bits m q w : Nat → Nat) (i d z : Nat) :=
  Fin ((widthOf bits q w z)^repeats m q i d z)

abbrev JointKey (r bits m q w : Nat → Nat) (i d z : Nat) :=
  Fin (Private.count r z) × Key bits m q w i d z

variable {bits m q w : Nat → Nat}

def check (Y : Pairs bits m q w) (i d z k : Nat) (s : Key bits m q w i d z) : Bool :=
  (Meter.verify (q z) k (probes (m z) (q z) d z) (budget i z)
    (list (logs Y z k) s)).value

def verify (r : Nat → Nat) (Y : Nat → Pairs bits m q w) (i d z k : Nat)
    (s : JointKey r bits m q w i d z) : Bool :=
  check (Y s.1.val) i d z k s.2

def Checked (r : Nat → Nat) (Y : Nat → Pairs bits m q w) : Prop :=
  ∃ i, ∀ d, Risk.SmallCount q (verify r Y i d)

theorem positive (r bits m q : Nat → Nat) (pw : ∀ z, 0 < w z) (i d z : Nat) :
    0 < Fintype.card (JointKey r bits m q w i d z) := by
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  exact Nat.mul_pos (Private.positive r z) (Nat.pow_pos (width_pos bits q pw z))

section Rate

open Neighborhood (Coord)

variable {P : Nat → Suite} {h r : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z))
    (e : ∀ z, (P z).SK ↪ Bits (bits z)) (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (r : Nat → Nat) (A : Players P bits m q)

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
    {hh K e S f r A} {X : Drawers P m q h w} (src : HeldOut.Exact X S) (pw : ∀ z, 0 < w z)

include src

theorem risk_eq (i d z k : Nat) :
    risk hh K e S f r A i d z k =
      Tally.portion (verify r (diagonal hh K e f A X) i d z (cap (q z+1) k)) := by
  rw [portion_two]
  apply congrArg mean
  funext j
  let a := cap (q z+1) k
  let φ := Prod.map (X z) id ∘ ticket (bits z) (w z) (q z+1)
  have law : MeasurePreserving φ (finite (Fin (widthOf bits q w z)))
      (draw (S z) (bits z) (m z) (q z) (h z)) :=
    ((src z).prod (MeasurePreserving.id _)).comp (finite_ticket _ _ _)
  simp only [verify,check,Meter.verify_value]
  exact tryout_eq law (reader hh K e f A z a j.val) (q z) a
    (probes (m z) (q z) d z) (budget i z)

include pw

theorem checked_iff :
    Checked r (diagonal hh K e f A X) ↔ Pilot hh K e S f r A := by
  unfold Checked Pilot
  apply exists_congr
  intro i
  apply forall_congr'
  intro d
  rw [← Risk.count_iff _ (positive r bits m q pw i d)]
  have eq : risk hh K e S f r A i d =
      Cap.amount q (fun z k ↦ Tally.portion (verify r (diagonal hh K e f A X) i d z k)) :=
    funext fun z ↦ funext fun k ↦ risk_eq src i d z k
  rw [eq]

theorem checked_criterion (pm : PolyBound m) (pq : PolyBound q) :
    Checked r (diagonal hh K e f A X) ↔ Criterion hh K e S f r A :=
  (checked_iff src pw).trans (pilot_iff pm pq)

end Rate

namespace Meter

open Cost (Tick)
open Learning.Meter (TraceCode)
open Training.Meter (arrays)

variable {Y : Pairs bits m q w}

def run (V : TraceCode (Training.Meter.records Y)) (pw : ∀ z, 0 < w z) (i d z k : Nat)
    (s : Key bits m q w i d z) : Tick Bool :=
  let a := Ideal.clamp (q z+2) k
  let t := V.gather (width_pos bits q pw) (repeats m q i d) z a.value (Panel.Meter.init bits q z) s
  let check := Meter.verify (q z) a.value (probes (m z) (q z) d z) (budget i z) t.value
  ⟨check.value,a.steps+t.steps+check.steps+5⟩

theorem run_value (V : TraceCode (Training.Meter.records Y)) (pw : ∀ z, 0 < w z) (i d z k : Nat)
    (s : Key bits m q w i d z) :
    (run V pw i d z k s).value = check Y i d z (cap (q z+1) k) s := by
  have e := V.gather_value (width_pos bits q pw) (repeats m q i d)
    z (cap (q z+1) k) (Panel.Meter.init bits q z) s
  have eq : (Ideal.clamp (q z+2) k).value = cap (q z+1) k := Ideal.clamp_value _ _
  simp only [run,eq,e]
  rfl

def priceAll (m q n C p : Nat) := 3*(q+2)+1+p+price m q n C+5

theorem run_steps (V : TraceCode (Training.Meter.records Y)) (pw : ∀ z, 0 < w z) (i d z k : Nat)
    (s : Key bits m q w i d z) {p : Nat}
    (fee : let t := V.gather (width_pos bits q pw) (repeats m q i d) z (cap (q z+1) k) (Panel.Meter.init bits q z) s
           t.steps ≤ p ∧ TraceCode.Sized (q z) t.value) :
    (run V pw i d z k s).steps ≤
      priceAll (m z) (q z) (probes (m z) (q z) d z) (budget i z) p := by
  have eq : (Ideal.clamp (q z+2) k).value = cap (q z+1) k := Ideal.clamp_value _ _
  simp only [run,eq]
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Ideal.clamp_steps _ _) fee.1)
    (verify_steps _ _ _ _ _ fee.2)) _

variable (pm : PolyBound m) (pq : PolyBound q) (pw : ∀ z, 0 < w z)

include pm pq

theorem work_poly {p : Nat → Nat} (pp : PolyBound p) (i d : Nat) :
    PolyBound (fun z ↦ priceAll (m z) (q z) (probes (m z) (q z) d z) (budget i z) (p z)) :=
  (((((PolyBound.const 3).mul (pq.add (PolyBound.const 2))).add (PolyBound.const 1)).add pp).add
    (price_poly pm pq (probes_poly pm pq d) (budget_poly i))).add (PolyBound.const 5)

theorem repeats_poly (i d : Nat) : PolyBound (repeats m q i d) :=
  total_poly (probes_poly pm pq d) (budget_poly i)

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

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Panel.Contact
