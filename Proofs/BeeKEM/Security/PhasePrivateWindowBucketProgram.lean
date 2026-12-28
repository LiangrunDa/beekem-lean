module

public import Proofs.BeeKEM.Security.PhasePrivateWindowBucketFew

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Private.Window

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Meter (Actor)
open Oracle
open Learning Learning.BatchFit Learning.BatchFit.Prune
open Sampling (Setup)
open Learning.BatchFit.Prune.Filtered.VCD.Input
open Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Meter
  (seeds steps plainTrace derivedTrace mode)

variable {P : Nat → Suite} {bits m q h r s L W N : Nat → Nat} {σ : Nat → Type}
open Pack (Feature Online)
open Cost (Tick)
open Lottery.Retry (mean mean_const)
open Residual (Amount magnitude)
open RandomBits (clipped)

open Pack.Meter (Routine)

namespace Sampler.Bucket

open Pack.Labeling (Buckets Limits Site)
open Joint (limits)
open Joint.Meter.Color (Lookup)
open Peel.Product
open Lottery.Retry (Dense hits)

variable {m q n W p : Nat} {F : Feature m q W}
    {D : Buckets m q n} {H : Fin n → Bool}
    (V : Mixed.Program F D H) (v : Fin (2^(chunk n*n)))

def consume (i : Fin n) : Tick Bool :=
  let mode := V.read i
  let digit := digits n (chunk n) v i
  ⟨threshold (if mode.value then half n else 1) digit,mode.steps + chunk n + n + 18⟩

theorem consume_value (i : Fin n) :
    (consume V v i).value = draw (coins H) v i := by
  simp only [consume,draw,coins,V.value]

def decideChange (slot : Option (Fin n)) : Tick Bool :=
  match slot with
  | none => ⟨false,1⟩
  | some i => consume V v i

theorem change_value (slot : Option (Fin n)) :
    (decideChange V v slot).value = (slot.map (draw (coins H) v)).getD false := by
  cases slot
  · rfl
  exact consume_value V v _

def eval (x : Site m q) : Tick Bool :=
  let base := V.base.run x
  let addr := V.addr.run x
  let flip := decideChange V v addr.value
  ⟨if flip.value then !base.value else base.value,base.steps+addr.steps+flip.steps+6⟩

theorem eval_value (x : Site m q) :
    (eval V v x).value = Fraction.applyBits D (draw (coins H) v) x := by
  simp only [eval,change_value,V.base.value,V.addr.value,Fraction.applyBits,
    Limits.edit,Buckets.read]
  rfl

def run : Routine (table D (coins H) v) where
  initial _ x := eval V v (.inl x)
  read _ j xs := eval V v (.inr (j,xs))
  initial_value _ x := eval_value V v (.inl x)
  read_value _ j xs := eval_value V v (.inr (j,xs))

def cost (p n : Nat) := p+p+(p+chunk n+n+18)+6

theorem cost_poly {p n : Nat → Nat} (pp : PolyBound p) (pn : PolyBound n) :
    PolyBound (fun z ↦ cost (p z) (n z)) :=
  ((pp.add pp).add (((pp.add (chunk_poly pn)).add pn).add (PolyBound.const 18))).add
    (PolyBound.const 6)

theorem eval_le (ready : V.Within p) (x : Site m q) :
    (eval V v x).steps ≤ cost p n := by
  have sub (i : Option (Fin n)) :
      (decideChange V v i).steps ≤ p+chunk n+n+18 := by
    cases i with
    | none => change 1 ≤ _; omega
    | some i =>
      exact Nat.add_le_add_right
        (Nat.add_le_add_right (Nat.add_le_add_right (ready.read i) _) _) _
  exact Nat.add_le_add_right
    (Nat.add_le_add (Nat.add_le_add (ready.base x) (ready.addr x)) (sub _)) _

theorem run_fast (ready : V.Within p) : (run V v).Within (cost p n) :=
  ⟨fun _ x ↦ eval_le V v ready (.inl x),fun _ i xs _ _ ↦ eval_le V v ready (.inr (i,xs))⟩

end Sampler.Bucket

end Proofs.BeeKEM.Security.Live.Phase.Private.Window
