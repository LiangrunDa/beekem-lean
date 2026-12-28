module

public import Proofs.BeeKEM.Security.PhaseLearningColorRelayTable
public import Proofs.BeeKEM.Security.PhaseCostManyRule

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Relay.Meter

open Wide Wide.Select Wide.Select.Common
open Pack (Feature Labeling)
open Pack.Labeling (Cells sameLog)
open HeldOut (Trace)
open Cost (Tick)
open Cost.Path (table_value table_steps)
open Lottery (Short)
open Select.Meter.Log (fillBound fill_poly testSome_value)
open Learning.Meter (TraceCode)
open Teach.Closure.Meter (Store Represents rounds rounds_steps rounds_poly roundPrice
  start start_steps startPrice)

open Select.Meter.Log (extract extract_steps extractBound extract_value extract_poly fits test_poly)
open Lottery.Audit (wallet wallet_value wallet_steps walletBound wallet_poly)
open Teach.Closure.Meter (indexPrice index_poly)

variable {m q W n p : Nat} {F : Feature m q W}
    (R : Store m q 1 W n) (k : Nat) (Y : Fin n → Trace m) (a b : Fin n)

def one : Tick Bool :=
  let seeds := prepare R b
  let t := rounds seeds.value (q+1)
  let users := Cost.Path.table (Teach.Closure.Meter.start R t.value 0)
  let mask : Mask m q := ⟨users.value,fun j ↦ t.value[a.val][j.val]⟩
  let log := extract (Y a).log
  let pass := wallet mask log.value k
  ⟨pass.value,seeds.steps+t.steps+users.steps+log.steps+pass.steps+10⟩

theorem one_value (h : Represents R (records F Y)) :
    (one R k Y a b).value = accepts F k Y a b := by
  simp only [one,prepare_value,table_value,extract_value,wallet_value]
  have row := fun j ↦ frozen R b h a j
  have leaf := fun x ↦ start_eq R b h a x
  simp only [row,leaf]
  rfl

def oneCost (m q W n : Nat) :=
  prepareCost q n + roundPrice q n 1 W (q+1) + fillBound (m+1) (startPrice q n 1) +
    extractBound (q+1) + walletBound q (q+1) + 10

theorem one_steps (len : TraceCode.Sized q Y) :
    (one R k Y a b).steps ≤ oneCost m q W n := by
  have bound : Select.Meter.Log.Fits (extract (Y a).log).value (q+1) := by
    rw [extract_value]
    exact Select.Meter.Log.fits (len a).1 (len a).2
  apply Nat.add_le_add_right _ 10
  apply Nat.add_le_add _ (wallet_steps _ _ k bound)
  apply Nat.add_le_add _ (extract_steps (len a).1)
  apply Nat.add_le_add (Nat.add_le_add (prepare_steps _ _) (rounds_steps _ _))
  apply table_steps
  exact fun x ↦ start_steps R _ _ x

theorem one_poly {m q W n : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (pn : PolyBound n) (pw : Short W) :
    PolyBound (fun z ↦ oneCost (m z) (q z) (W z) (n z)) :=
  let slots := pq.add (PolyBound.const 1)
  let l := PolyBound.const (Nat.clog 2 1)
  let r := rounds_poly (B := fun _ ↦ 1) pq pn l pw slots
  let read := test_poly pn (((test_poly slots (PolyBound.const 7)).add l).add (PolyBound.const 6))
  let init := fill_poly (pm.add (PolyBound.const 1)) read
  (((((prepare_poly pq pn).add r).add init).add (extract_poly slots)).add
    (wallet_poly pq slots)).add (PolyBound.const 10)

variable (D : Feature.Program F)

def run (D : Feature.Program F) (k n : Nat) (Y : Fin n → Trace m) (a b : Fin n) : Tick Bool :=
  let c := Vector.ofFn fun _ : Fin n ↦ (0 : Fin 1)
  let table := BatchFit.Meter.index D Y c
  let left := one table.value k Y a b
  let right := one table.value k Y b a
  ⟨!(left.value && right.value),3*n+table.steps+left.steps+right.steps+6⟩

def program : Many.Meter.Program (rule F) where
  field := D
  run := run D
  correct k n v i j := by
    have h := BatchFit.Meter.represents D v (Vector.ofFn fun _ : Fin n ↦ (0 : Fin 1)) rfl
    change Represents _ (records F v) at h
    simp only [run,one_value _ _ _ _ _ h]
    rfl

def cost (m q W n p : Nat) :=
  3*n + indexPrice m q n (p+2) + oneCost m q W n + oneCost m q W n + 6 + p

theorem program_within (D : Feature.Program F) (k n : Nat) (fast : D.Within p) :
    (program D).Within k n (cost m q W n p) := by
  constructor
  · exact fun i xs l h ↦ (fast i xs l h).trans (Nat.le_add_left _ _)
  intro v len i j
  apply le_trans _ (Nat.le_add_right _ p)
  apply Nat.add_le_add_right _ 6
  apply Nat.add_le_add _ (one_steps _ _ _ _ _ len)
  apply Nat.add_le_add _ (one_steps _ _ _ _ _ len)
  exact Nat.add_le_add_left (BatchFit.Meter.index_steps D v _ fast len) (3*n)

theorem cost_poly {m q W n p : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (pn : PolyBound n) (pw : Short W) (pp : PolyBound p) :
    PolyBound (fun z ↦ cost (m z) (q z) (W z) (n z) (p z)) :=
  let each := one_poly pm pq pn pw
  let setup := index_poly pm pq pn (pp.add (PolyBound.const 2))
  ((((((PolyBound.const 3).mul pn).add setup).add each).add each).add (PolyBound.const 6)).add pp

def compiler {m q W : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q) (pw : Short W) :
    Many.Meter.Compiler (m := m) (q := q) (W := W) (fun _ ↦ Relay.rule) where
  make _ := program
  poly n p pn pp := ⟨_,cost_poly (p := p) pm pq pn pw pp,fun z {_} D k fast ↦ program_within D k (n z) fast⟩

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Relay.Meter
