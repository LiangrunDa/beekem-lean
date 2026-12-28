module

public import Proofs.BeeKEM.Security.PhasePrivateWindowFee
public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredVCDPanelCharge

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

namespace BatchTest

open Learning.Meter (TraceCode)
open Training Filtered
open Cost (Tick)

variable {P : Nat → Suite} {bits m q h w r : Nat → Nat} {σ : Nat → Type}

section Code

variable {Y : Nat → Nat → Ordinary.Pairs bits m q w}
    (D : Nat → DrawCode r σ)
    (V : ∀ a j, TraceCode (Training.Meter.records (Y a j)))
    (pw : ∀ z, 0 < w z)

abbrev BatchSeed (r bits m q w : Nat → Nat) (i d z : Nat) :=
  Panel.Both r bits m q w (Panel.double (VCD.budget i)) d z

def test (i d z k : Nat) (s : BatchSeed r bits m q w i d z) : Tick Bool :=
  let a := Filtered.VCD.Input.Ideal.clamp (q z+2) k
  let start := D a.value z s.1
  let check := Panel.Meter.run (V a.value s.1.val) pw i d z k s.2
  ⟨check.value,a.steps+(Panel.Meter.repeats m q i d z+1)*(start.steps+4)+check.steps+3⟩

theorem value (i d z k : Nat) (s : BatchSeed r bits m q w i d z) :
    (test D V pw i d z k s).value =
      Panel.checkBoth r (VCD.budget i) d (fun j z k ↦ Y k j z k)
        z (cap (q z+1) k) s := by
  have eq : (Filtered.VCD.Input.Ideal.clamp (q z+2) k).value = cap (q z+1) k :=
    Filtered.VCD.Input.Ideal.clamp_value _ _
  simp only [test,eq,Panel.Meter.run_value]
  rfl

def Timed (i d : Nat) :=
  ∃ v, PolyBound v ∧ ∀ z k, 1 ≤ k → ∀ s, (test D V pw i d z k s).steps ≤ v z

theorem fast (pm : PolyBound m) (pq : PolyBound q) (init : Window.SetupCost D)
    (cheap : Training.Meter.Bounded (fun j ↦ V (Nat.unpair j).1 (Nat.unpair j).2))
    (i d : Nat) : Timed D V pw i d := by
  obtain ⟨p,pp,fee⟩ := init
  obtain ⟨u,pu,cost⟩ := Panel.Meter.uniform pm pq pw _ cheap i d
  let clamp := ((PolyBound.const 3).mul (pq.add (PolyBound.const 2))).add (PolyBound.const 1)
  let actors := ((Panel.Meter.repeats_poly pm pq i d).add (PolyBound.const 1)).mul
    (pp.add (PolyBound.const 4))
  refine ⟨_,((clamp.add actors).add pu).add (PolyBound.const 3),?_⟩
  intro z k hk s
  let a := (Filtered.VCD.Input.Ideal.clamp (q z+2) k).value
  have ready := Window.unpair (P := fun a j ↦
    (Panel.Meter.run (V a j) pw i d z k s.2).steps ≤ u z)
    (fun j ↦ cost j z k hk s.2) a s.1.val
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add
    (Filtered.VCD.Input.Ideal.clamp_steps _ _)
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (fee a z s.1) 4))) ready) 3

theorem short (pb : PolyBound bits) (pm : PolyBound m) (pq : PolyBound q)
    (pr : PolyBound r) (sw : Lottery.Short w) (i d : Nat) :
    Lottery.Short (fun z ↦ Fintype.card (BatchSeed r bits m q w i d z)) := by
  simp only [BatchSeed,Panel.Both,Panel.Tickets,Fintype.card_prod,Fintype.card_fin]
  exact (Private.short pr).mul (Panel.Meter.short pm pq pb sw i d)

end Code

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    (hh : ∀ z, 0 < h z) (S : Setup P bits) (room : ∀ z, Nat.clog 2 (q z+2) < h z)
    (A : Nat → Original P bits m σ r) (T : Nat → Tagged P bits m q σ r)
    (ok : S.Fast) (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)

include ok pm pq ph

theorem raw_fast (active : Window.RawReady q A) (i d : Nat) :
    Timed A (fun a j ↦ plainTrace S hh room (fix (A a) j)) (S.T.positive m q h) i d := by
  obtain ⟨u,pu,fee⟩ := active.fixed
  refine fast _ _ _ pm pq active.1 ?_ i d
  exact Training.Meter.simulate_uniform _ _ _ _ _ _ _ _ _ ok.bits pm pq ph
    ((S.fast ok).program pm pq ph)
    ⟨u,pu,fun j ↦ Lottery.Audit.original_price (fee (Nat.unpair j).1 (Nat.unpair j).2)⟩

theorem flex_fast (active : Window.FlexReady T) (i d : Nat) :
    Timed T (fun a j ↦ derivedTrace S hh room (fix (T a) j)) (S.T.positive m q h) i d := by
  obtain ⟨u,pu,fee⟩ := active.fixed
  refine fast _ _ _ pm pq active.1 ?_ i d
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
    (lim : ∀ z k, 1 ≤ k → k ≤ q z+2 → ∀ j : Fin (Private.count r z), ∀ t,
      Game.QueryBound (F k j.val z t) (q z+1))

omit ok pm pq ph in
include src lim in
theorem measured (i d z k : Nat) (hk : 1 ≤ k) :
    Panel.window hh K e L f r F (VCD.budget i) d z k =
      Tally.portion (fun s ↦ (test D V pw i d z k s).value) := by
  rw [Panel.window_eq src lim _ _ _ _ hk]
  apply congrArg Tally.portion
  funext s
  exact (value D V pw i d z k s).symm

end Probability

end BatchTest

end Proofs.BeeKEM.Security.Live.Phase.Private.Ideal
