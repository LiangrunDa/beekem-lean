module

public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredVCDIdealLaw
public import Proofs.BeeKEM.Security.PhaseCostPruneAdvice

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input.Ideal

open Wide Wide.Select Wide.Select.Common
open HeldOut (Trace)
open Pack (Feature)
open MeasureTheory IdealSecret SingleChallenge
open Batch.Path (Sources)
open Lottery.Retry (mean mean_const)
open Phase.Auto (Cuts)
open Residual (Amount magnitude)
open Oracle.RandomBits (SameTraining)

open Cost (Tick)
open Ordinary (observation)
open ByKey.Meter (RawGenerators RawFast FlexGenerators FlexFast lifted)
open Pack.Keyed.Meter (Routine)

section Window

def clamp : Nat → Nat → Tick Nat
  | 0, _ | _+1, 0 => ⟨0,1⟩
  | t+1,k+1 =>
    let a := clamp t k
    ⟨a.value+1,a.steps+3⟩

theorem clamp_value (u k : Nat) : (clamp u k).value = min k u := by
  induction u generalizing k with
  | zero => simp [clamp]
  | succ u ih =>
    cases k with
    | zero => simp [clamp]
    | succ k =>
      rw [clamp]
      simp only [ih]
      omega

theorem clamp_steps (u k : Nat) : (clamp u k).steps ≤ 3*u+1 := by
  induction u generalizing k with
  | zero => exact le_rfl
  | succ u ih =>
    cases k with
    | zero => simp [clamp]
    | succ k =>
      change (clamp u k).steps + 3 ≤ _
      have := ih k
      omega

def access (q k : Nat) : Tick (Fin (q+3)) :=
  let a := clamp (q+2) k
  ⟨⟨a.value,by simp only [a,clamp_value]; omega⟩,a.steps+2⟩

theorem access_eq (q k : Nat) : (access q k).value = index q k :=
  Fin.ext (clamp_value (q+2) k)

end Window

variable {P : Nat → Suite} {bits m q h B : Nat → Nat}
    (a : Pages m q B)

def page (z k : Nat) : Tick (Bits (Teach.capacity (m z) (q z) (B z) 1)) :=
  let t := access (q z) k
  let book := Vector.ofFn (a z)
  ⟨book[t.value.val],t.steps + 3 * space m q B z + 8⟩

theorem page_eq (z k : Nat) : (page a z k).value = a z (index (q z) k) := by
  simp only [page,access_eq,Vector.getElem_ofFn]

def note (z k : Nat) : Advice.Note 0 (m z) (q z) 1 (B z) 1 :=
  (⟨0,by simp⟩, (page a z k).value)

theorem lookup (z k : Nat) : Advice.read (note a z k) = get a z k := by
  funext c
  simp only [Advice.read,note,page_eq,get]

def field (m q : Nat) : Feature.Program (observation m q) :=
  ⟨fun _ _ ↦ ⟨0,1⟩,fun _ _ ↦ rfl⟩

theorem field_ok (m q : Nat) : (field m q).Within 1 := fun _ _ _ _ ↦ le_rfl

variable (P bits h) (pos : ∀ z, 0 < B z)

def loaded (z k : Nat) :=
  Advice.Meter.online (P z) (h z) (pos z) (field _ _) (note a z k)

def make (z k : Nat) : Routine
    (install (P z) (h z) (pos z) (observation (m z) (q z)) (decode (get a z k))) where
  slice := (loaded P h a pos z k).slice
  use := (loaded P h a pos z k).use
  initial := (loaded P h a pos z k).initial
  read := (loaded P h a pos z k).read
  initial_value i u keys := by
    rw [(loaded P h a pos z k).initial_value,← lookup]
  read_value i s keys prev xs := by
    rw [(loaded P h a pos z k).read_value,← lookup]

theorem make_steps (z k t : Nat) :
    (make P h a pos z k).Within (t + Advice.Meter.price 0 (m z) (q z) 1 (B z) 1 1) := by
  have cheap := Advice.Meter.online_within (P z) (h z) (pos z) (field _ _) (note a z k)
    (field_ok _ _)
  exact ⟨fun i xs l v ↦ (cheap.slice i xs l v).trans (Nat.le_add_left _ _),
    fun x c ↦ (cheap.use x c).trans (Nat.le_add_left _ _),
    fun i u key ↦ (cheap.initial i u key).trans (Nat.le_add_left _ _),
    fun i s keys prev xs l v ↦ (cheap.read i s keys prev xs l v).trans (Nat.le_add_left _ _)⟩

def device : RawGenerators (build P bits h pos a) :=
  fun z k _ ↦ ⟨make P h a pos z k, (page a z k).steps⟩

def bill (m q B : Nat → Nat) := fun z ↦
  ((3 * (q z+2)+1+2) + 3 * space m q B z + 8) +
    Advice.Meter.price 0 (m z) (q z) 1 (B z) 1 1

theorem bill_poly (pm : PolyBound m) (pq : PolyBound q) (pB : PolyBound B) :
    PolyBound (bill m q B) :=
  let p := (((PolyBound.const 3).mul (pq.add (PolyBound.const 2))).add
    (PolyBound.const 1)).add (PolyBound.const 2)
  let load := (p.add ((PolyBound.const 3).mul (space_poly pm pq pB))).add (PolyBound.const 8)
  load.add (Advice.Meter.toll_poly (PolyBound.const 0) pm pq (PolyBound.const 1) pB
    (PolyBound.const 1) (PolyBound.const 1))

theorem fast (pm : PolyBound m) (pq : PolyBound q) (pB : PolyBound B) :
    RawFast (device P bits h a pos) := by
  refine ⟨_,bill_poly pm pq pB,?_⟩
  intro z k _ d
  constructor
  · exact (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add_right (clamp_steps (q z+2) k) 2) _) _).trans (Nat.le_add_right _ _)
  exact make_steps P h a pos z k _

theorem lifted_fast (pm : PolyBound m) (pq : PolyBound q) (pB : PolyBound B) :
    FlexFast (lifted (device P bits h a pos)) :=
  ByKey.Meter.lifted_fast _ (fast P bits h a pos pm pq pB)

inductive Original (P : Nat → Suite) (bits m q h B : Nat → Nat) (pos : ∀ z, 0 < B z) :
    ByKey.Meter.RawPermit P bits m q h (fun _ ↦ 1) B where
  | run (a : Pages m q B) (size : PolyBound (space m q B)) :
      Original P bits m q h B pos (Direct.cuts q) (Direct.schedule q)
        (build P bits h pos a) (device P bits h a pos)

inductive Tagged (P : Nat → Suite) (bits m q h B : Nat → Nat) (pos : ∀ z, 0 < B z) :
    ByKey.Meter.FlexPermit P bits m q h (fun _ ↦ 1) B where
  | run (a : Pages m q B) (size : PolyBound (space m q B)) :
      Tagged P bits m q h B pos (Direct.cuts q) (Direct.schedule q)
        (ByKey.lift (build P bits h pos a)) (lifted (device P bits h a pos))

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input.Ideal
