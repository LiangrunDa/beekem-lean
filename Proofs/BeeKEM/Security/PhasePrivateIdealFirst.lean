module

public import Proofs.BeeKEM.Security.PhasePrivateWindowFee
public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredVCDFirstExact

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Private.Ideal

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Meter (Actor)
open Oracle
open Learning Learning.BatchFit Learning.BatchFit.Prune
open Sampling (Setup)
open Learning.BatchFit.Prune.Filtered.VCD.Input
open Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Meter
  (seeds steps plainTrace derivedTrace mode)

namespace WidthTest

open Learning.Meter (TraceCode)
open Training Training.Panel Filtered
open Cost (Tick)

variable {P : Nat → Suite} {bits m q h w r : Nat → Nat} {σ : Nat → Type}

section Code

variable {Y : Nat → Nat → Ordinary.Pairs bits m q w}
    (D : Nat → DrawCode r σ)
    (V : ∀ a j, TraceCode (Training.Meter.records (Y a j)))
    (pw : ∀ z, 0 < w z)

abbrev BatchSeed (r bits q w : Nat → Nat) (d z : Nat) :=
  Fin (Private.count r z) × First.Meter.Key bits q w (VCD.budget d) z

def test (d z k : Nat) (s : BatchSeed r bits q w d z) : Tick Nat :=
  let a := Filtered.VCD.Input.Ideal.clamp (q z+2) k
  let start := D a.value z s.1
  let check := First.Meter.run (V a.value s.1.val) pw (VCD.budget d) z k s.2
  ⟨check.value,a.steps+(VCD.budget d z+1)*(start.steps+4)+check.steps+3⟩

theorem value (d z k : Nat) (s : BatchSeed r bits q w d z) :
    (test D V pw d z k s).value =
      (First.Meter.score (q z) (cap (q z+1) k)
        (list (logs (Y (cap (q z+1) k) s.1.val) z (cap (q z+1) k)) s.2)).value := by
  have eq : (Filtered.VCD.Input.Ideal.clamp (q z+2) k).value = cap (q z+1) k :=
    Filtered.VCD.Input.Ideal.clamp_value _ _
  simp only [test,eq,First.Meter.run_value]

def Timed (d : Nat) :=
  ∃ v, PolyBound v ∧ ∀ z k, 1 ≤ k → ∀ s, (test D V pw d z k s).steps ≤ v z

theorem fast (pm : PolyBound m) (pq : PolyBound q) (init : Window.SetupCost D)
    (cheap : Training.Meter.Bounded (fun j ↦ V (Nat.unpair j).1 (Nat.unpair j).2))
    (d : Nat) : Timed D V pw d := by
  obtain ⟨p,pp,fee⟩ := init
  obtain ⟨u,pu,cost⟩ := First.Meter.uniform _ pw pm pq cheap (VCD.budget_poly d)
  let clamp := ((PolyBound.const 3).mul (pq.add (PolyBound.const 2))).add (PolyBound.const 1)
  let actors := ((VCD.budget_poly d).add (PolyBound.const 1)).mul
    (pp.add (PolyBound.const 4))
  refine ⟨_,((clamp.add actors).add pu).add (PolyBound.const 3),?_⟩
  intro z k hk s
  let a := (Filtered.VCD.Input.Ideal.clamp (q z+2) k).value
  have ready := Window.unpair (P := fun a j ↦
    (First.Meter.run (V a j) pw (VCD.budget d) z k s.2).steps ≤ u z)
    (fun j ↦ cost j z k hk s.2) a s.1.val
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add
    (Filtered.VCD.Input.Ideal.clamp_steps _ _)
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (fee a z s.1) 4))) ready) 3

theorem short (pb : PolyBound bits) (pq : PolyBound q)
    (pr : PolyBound r) (sw : Lottery.Short w) (d : Nat) :
    Lottery.Short (fun z ↦ Fintype.card (BatchSeed r bits q w d z)) := by
  simp only [BatchSeed,First.Meter.Key,Fintype.card_prod,Fintype.card_fin]
  exact (Private.short pr).mul (First.Meter.short pb pq sw (VCD.budget_poly d))

end Code

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    (hh : ∀ z, 0 < h z) (S : Setup P bits) (room : ∀ z, Nat.clog 2 (q z+2) < h z)
    (A : Nat → Original P bits m σ r) (T : Nat → Tagged P bits m q σ r)
    (ok : S.Fast) (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)

include ok pm pq ph

theorem raw_fast (active : Window.RawReady q A) (d : Nat) :
    Timed A (fun a j ↦ plainTrace S hh room (fix (A a) j)) (S.T.positive m q h) d := by
  obtain ⟨u,pu,fee⟩ := active.fixed
  refine fast _ _ _ pm pq active.1 ?_ d
  exact Training.Meter.simulate_uniform _ _ _ _ _ _ _ _ _ ok.bits pm pq ph
    ((S.fast ok).program pm pq ph)
    ⟨u,pu,fun j ↦ Lottery.Audit.original_price (fee (Nat.unpair j).1 (Nat.unpair j).2)⟩

theorem flex_fast (active : Window.FlexReady T) (d : Nat) :
    Timed T (fun a j ↦ derivedTrace S hh room (fix (T a) j)) (S.T.positive m q h) d := by
  obtain ⟨u,pu,fee⟩ := active.fixed
  refine fast _ _ _ pm pq active.1 ?_ d
  exact Training.Meter.simulate_uniform _ _ _ _ _ _ _ _ _ ok.bits pm pq ph
    ((S.fast ok).program pm pq ph) ⟨u,pu,fun j ↦ fee (Nat.unpair j).1 (Nat.unpair j).2⟩

section Probability

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {L : ∀ z, Sources (P z) Unit}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}
    {X : Drawers P m q h w} {F : Panel.Players P bits m q}
    (D : Nat → DrawCode r σ)
    (V : ∀ a j, TraceCode (Training.Meter.records (Ordinary.runs hh K e f (F a j) X)))
    (pw : ∀ z, 0 < w z) (src : HeldOut.Exact X L)

omit ok pm pq ph in
include src in
theorem measured (d z k : Nat) (j : Fin (count r z)) :
    let a := cap (q z+1) k
    First.expected (Contact.draw (L z) (bits z) (m z) (q z) (h z))
      (Contact.reader hh K e f F z a j.val) (q z) a (VCD.budget d z) =
    Lottery.Retry.mean (fun s ↦ ((test D V pw d z k (j,s)).value : ℝ)) := by
  intro a
  rw [First.computed src]
  apply congrArg Lottery.Retry.mean
  funext s
  rw [value]
  rfl

end Probability

end WidthTest

end Proofs.BeeKEM.Security.Live.Phase.Private.Ideal
