module

public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredVCDPairedMeter

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Paired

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
open Joint.Meter (PairCode)

variable {P : Nat → Suite} {bits m q h w r : Nat → Nat} {σ : Nat → Type}
    {J : Cuts q (fun _ ↦ 1)}
    {hh : ∀ z, 0 < h z} {K : ∀ z, Keys (P z)}
    {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}
    {X : Drawers P m q h w} {A : Nat → Derived.Actors P bits m q}

variable (D : Private.DrawCode r σ)
    (V : ∀ j, PairCode (Joint.records J hh K e f (A j) X))
    (pw : ∀ z, 0 < w z)

def test (i d z k : Nat) (s : SeedPair r bits m q w i d z) : Tick Bool :=
  let a := Ideal.clamp (q z+2) k
  let u := Panel.Meter.init bits q z
  let start := D z s.1
  let table := (V s.1.val).gather (width_pos bits q pw) (length m q i d) z a.value u s.2
  let v := score (q z) a.value table.value
  ⟨decide (budget i z ≤ 2*v.value), a.steps+(length m q i d z+1)*(start.steps+4)+
    table.steps+v.steps+(i+9)⟩

def Timed (i d : Nat) : Prop :=
  ∃ p, PolyBound p ∧ ∀ z k, 1 ≤ k → ∀ s, (test D V pw i d z k s).steps ≤ p z

theorem value (lim : ∀ j z x, Game.QueryBound (A j z x) (q z+1))
    (i d z k : Nat) (s : SeedPair r bits m q w i d z) :
    (test D V pw i d z k s).value =
      joint r (fun j ↦ runs hh K e f (A j) X) i d z (cap (q z+1) k) s := by
  let a := cap (q z+1) k
  let u := Panel.Meter.init bits q z
  let G := generate (m z) (q z) (h z) (hh z) (K z) (e z)
  let F := Joint.records J hh K e f (A s.1.val) X z a u
  let Z := runs hh K e f (A s.1.val) X z a
  have eq : batch (q z) a (list F s.2) = batch (q z) a (list Z s.2) := by
    funext b
    exact retained a G (f z) (A s.1.val z) (lim s.1.val z) (J z) u _ _
  have hk : (Ideal.clamp (q z+2) k).value = a := Ideal.clamp_value _ _
  have collected := (V s.1.val).gather_value (width_pos bits q pw) (length m q i d)
    z a u s.2
  rw [select_eq (width_pos bits q pw z) s.2] at collected
  simp only [test,hk,score_value]
  rw [collected]
  change decide (budget i z ≤ 2*Panel.width (q z) a (batch (q z) a (list F s.2))) = _
  rw [eq]
  rfl

theorem counts (lim : ∀ j z x, Game.QueryBound (A j z x) (q z+1)) :
    Counts r (fun j ↦ runs hh K e f (A j) X) ↔
      ∀ d, ∃ i l : Nat, ∀ z ≥ l, ∀ k, 1 ≤ k → k ≤ q z+2 →
        z^(d+2) * (Tally.yes (fun s ↦ (test D V pw i d z k s).value)).card ≤
          Fintype.card (SeedPair r bits m q w i d z) := by
  unfold Counts
  refine forall_congr' fun d ↦ exists_congr fun i ↦ exists_congr fun l ↦
    forall_congr' fun z ↦ forall_congr' fun _ ↦ forall_congr' fun k ↦
      forall_congr' fun _ ↦ forall_congr' fun le ↦ ?_
  simp only [value D V pw lim,cap,min_eq_left le]

theorem timed (pm : PolyBound m) (pq : PolyBound q) (init : Private.Fast D)
    (ready : Private.FastPairs V) (i d : Nat) : Timed D V pw i d := by
  obtain ⟨p,pp,price⟩ := init
  have pt := length_poly pm pq i d
  obtain ⟨u,pu,fee⟩ := Private.gather_fast V (width_pos bits q pw) pt ready
  let clamp := ((PolyBound.const 3).mul (pq.add (PolyBound.const 2))).add (PolyBound.const 1)
  let start := (pt.add (PolyBound.const 1)).mul (pp.add (PolyBound.const 4))
  refine ⟨_,(((clamp.add start).add pu).add (cost_poly pm pq pt)).add (PolyBound.const (i+9)),?_⟩
  intro z k hk s
  let a := Ideal.clamp (q z+2) k
  have hk' : 1 ≤ a.value := (Ideal.clamp_value _ _).symm ▸ cap_pos (q z+1) hk
  obtain ⟨total,len⟩ := fee s.1.val z a.value hk' (Panel.Meter.init bits q z) s.2
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Ideal.clamp_steps _ _) (Nat.mul_le_mul_left _ (Nat.add_le_add_right (price z s.1) 4)))
    total) (score_steps _ len)) _

theorem short (pm : PolyBound m) (pb : PolyBound bits) (pq : PolyBound q)
    (pr : PolyBound r) (sw : Lottery.Short w) (i d : Nat) :
    Lottery.Short (fun z ↦ Fintype.card (SeedPair r bits m q w i d z)) := by
  simp only [SeedPair,Index,Fintype.card_prod,Fintype.card_fin]
  exact (Private.short pr).mul (Panel.First.Meter.short pb pq sw (length_poly pm pq i d))

end Meter

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Paired
