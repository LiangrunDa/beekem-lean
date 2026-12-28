module

public import Proofs.BeeKEM.Security.PhasePrivateBinarySeed

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Private.Binary

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Meter (Actor)
open Oracle
open Learning Learning.BatchFit Learning.BatchFit.Prune
open Sampling (Setup)
open Learning.BatchFit.Prune.Filtered.VCD.Input
open Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Meter
  (seeds steps plainTrace derivedTrace mode)

open Oracle.RandomBits (clipped)

variable {P : Nat → Suite} {bits m q h r : Nat → Nat} {σ : Nat → Type}

open scoped ENNReal
open Residual (Amount Lower deficit magnitude)
open Window (UpTo Book RawReady FlexReady)
open Lottery.Retry (mean mean_const)
variable {L W s : Nat → Nat}

open Window.Extra (join unpack width)
open Training.Panel
open Training.Meter (Bounded records)
open Learning.Meter (TraceCode)
open Cost (Tick ViewBound)
open HeldOut (Trace)

variable {w t : Nat → Nat}

open Pack (Online Feature)
open Pack.Meter (Routine)
open Prune.Meter (union union_within union_poly unionCost lookup_bound)
open Training.Meter (union_eq)
open BatchFit.Meter (Code)

section Table

variable {m q B W t p b : Nat} {C : BatchFit.Plan m q B W} {Y : Fin t → Trace m}

def castTable {U V : Online m q B} (eq : U = V) (R : Routine U) : Routine V where
  initial := R.initial
  read := R.read
  initial_value i a := by
    rw [← eq]
    exact R.initial_value i a
  read_value i a xs := by
    rw [← eq]
    exact R.read_value i a xs

variable (a : Nat) (D : Tick (Code C)) (A : Tick (Fin t → Trace m)) (same : A.value = Y)

def program : Tick (Routine (Training.union C a Y)) :=
  let labels := D.value.label a t A.value
  let tbl := union D.value.field A.value (fun j ↦ labels.value[j.val])
  ⟨castTable (union_eq a D A same) tbl.value,
    D.steps + A.steps + labels.steps + tbl.steps + 7⟩

def price (m q t B W p b : Nat) :=
  p + b + p + unionCost m q t B W p + 7

theorem cheap (load : D.steps ≤ p) (fast : D.value.Within a t p) (fee : A.steps ≤ b)
    (len : TraceCode.Sized q A.value) :
    (program a D A same).steps ≤ price m q t B W p b ∧
      (program a D A same).value.Within (price m q t B W p b) := by
  let labels := D.value.label a t A.value
  have ok := union_within D.value.field A.value (fun j ↦ labels.value[j.val]) fast.field len
  have le : unionCost m q t B W p ≤ price m q t B W p b :=
    (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  refine ⟨Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add load fee) (fast.label _ len)) ok.1) 7,?_⟩
  exact ⟨fun i u ↦ (ok.2.initial i u).trans le,fun i s xs l v ↦
    (ok.2.read i s xs l v).trans le⟩

end Table

theorem price_poly {B p b : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (pt : PolyBound t) (pB : PolyBound B) (pW : Lottery.Short W)
    (pp : PolyBound p) (pb : PolyBound b) :
    PolyBound (fun z ↦ price (m z) (q z) (t z) (B z) (W z) (p z) (b z)) :=
  (((pp.add pb).add pp).add (union_poly pm pq pt pB.clog_two pW pp)).add (PolyBound.const 7)

def zeroSeed (bits q : Nat → Nat) (z : Nat) : Seeds bits q (fun _ ↦ 1) z :=
  ⟨0,by dsimp; positivity⟩

variable {Y : Nat → Nat → Ordinary.Pairs bits m q w}
    (D : Nat → DrawCode r σ)
    (V : ∀ a j, TraceCode (records (Y a j)))
    (pw : ∀ z, 0 < w z)
    (i d : Nat) (eq : Seeded bits q w (Diagonal.length m q i d))

def data (i d : Nat) (z a : Nat) (j : Fin (count r z))
    (v : Fin (widthOf bits q w z ^ Diagonal.length m q i d z)) :
    Fin (Diagonal.length m q i d z) → Trace (m z) :=
  list (Training.logs (filter (Y a j.val)) z a) v

def book : Book m q (Training.count m q i d) (fun _ ↦ 1) where
  positive z := (Training.plans m q i d z 0).pos
  rows j z a :=
    let u := index r eq z j
    Training.union (Training.plans m q i d z a) a (data (Y := Y) i d z a u.1 u.2)
  field _ z a := (Training.plans m q i d z a).field
  routine j z a :=
    let u := index r eq z j
    let start := D a z u.1
    let code := Training.codes bits m q i d z a (zeroSeed bits q z)
    let samples := (filtered (V a u.1.val)).gather (width_pos bits q pw)
      (Diagonal.length m q i d) z a (zeroSeed bits q z) u.2
    let tb := program (Y := data (Y := Y) i d z a u.1 u.2) a code samples
      ((filtered (V a u.1.val)).gather_value _ _ _ _ _ _)
    ⟨tb.value,tb.steps + (Diagonal.length m q i d z+1)*(start.steps+4) +
      (r z + extra bits q w (Diagonal.length m q i d) z + 8)⟩
  read _ z a :=
    let code := Training.codes bits m q i d z a (zeroSeed bits q z)
    ⟨code.value.field,code.steps⟩

theorem book_fast (pm : PolyBound m) (pq : PolyBound q) (pr : PolyBound r)
    (pe : PolyBound (extra bits q w (Diagonal.length m q i d))) (init : Window.SetupCost D)
    (ready : Bounded (fun j ↦ V (Nat.unpair j).1 (Nat.unpair j).2)) :
    (book D V pw i d eq).Fast := by
  let t := Diagonal.length m q i d
  have pt := Diagonal.length_poly pm pq i d
  obtain ⟨p,pp,charged⟩ := Training.fast bits pm pq i d t pt
  obtain ⟨u,pu,cost⟩ := init
  obtain ⟨b,pb,fee⟩ := Training.Meter.arrays _ pw pt (filtered_bounded ready)
  have pc := price_poly pm pq pt (Training.count_poly pm pq i d)
    (PolyBound.const 1).clog_two pp pb
  have pa := (pt.add (PolyBound.const 1)).mul (pu.add (PolyBound.const 4))
  refine ⟨_,_,pp,(pc.add pa).add ((pr.add pe).add (PolyBound.const 8)),?_⟩
  intro j z a ha
  let x := index r eq z j
  let seed := zeroSeed bits q z
  let prog := Training.codes bits m q i d z a seed
  let samples := (filtered (V a x.1.val)).gather (width_pos bits q pw) t z a seed x.2
  have value : samples.value = data (Y := Y) i d z a x.1 x.2 :=
    (filtered (V a x.1.val)).gather_value _ _ _ _ _ _
  have paid : samples.steps ≤ b z ∧ TraceCode.Sized (q z) samples.value := by
    have h := fee (Nat.pair a x.1.val) z a ha seed x.2
    rw [Nat.unpair_pair] at h
    exact h
  have fit := charged z a ha seed
  have tbl := cheap a prog samples value fit.1 fit.2 paid.1 paid.2
  have le := Nat.mul_le_mul_left (t z+1) (Nat.add_le_add_right (cost a z x.1) 4)
  refine ⟨Nat.add_le_add_right (Nat.add_le_add tbl.1 le) _,fit.1,?_,fit.2.field⟩
  exact ⟨fun y p ↦ ((tbl.2.initial y p).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _),
    fun y s xs l v ↦ ((tbl.2.read y s xs l v).trans (Nat.le_add_right _ _)).trans
      (Nat.le_add_right _ _)⟩

end Proofs.BeeKEM.Security.Live.Phase.Private.Binary
