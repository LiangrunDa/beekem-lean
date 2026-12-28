module

public import Proofs.BeeKEM.Security.PhasePrivateWindowFee
public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredVCDDiagonalGrowth
public import Proofs.BeeKEM.Security.PhasePrivateJoint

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

namespace DiagonalTest

open Learning.Meter (TraceCode)
open Training Training.Panel Filtered
open Cost (Tick)

variable {P : Nat → Suite} {bits m q h w r : Nat → Nat} {σ : Nat → Type}

section Code

variable {Y : Nat → Nat → Ordinary.Pairs bits m q w}
    (D : Nat → DrawCode r σ)
    (V : ∀ a j, TraceCode (Training.Meter.records (Y a j)))
    (pw : ∀ z, 0 < w z)

abbrev BatchSeed (r bits m q w : Nat → Nat) (i d z : Nat) :=
  Fin (Private.count r z) × First.Meter.Key bits q w (Diagonal.length m q i d) z

def test (i d z k : Nat) (s : BatchSeed r bits m q w i d z) : Tick Bool :=
  let a := Filtered.VCD.Input.Ideal.clamp (q z+2) k
  let start := D a.value z s.1
  let check := First.Meter.run (V a.value s.1.val) pw (Diagonal.length m q i d) z k s.2
  ⟨decide (VCD.budget i z ≤ 2*check.value),a.steps+(Diagonal.length m q i d z+1)*(start.steps+4)+check.steps+(i+6)⟩

theorem value (i d z k : Nat) (s : BatchSeed r bits m q w i d z) :
    (test D V pw i d z k s).value =
      Diagonal.rejected (q z) (cap (q z+1) k) (VCD.budget i z)
        (list (logs (Y (cap (q z+1) k) s.1.val) z (cap (q z+1) k)) s.2) := by
  have eq : (Filtered.VCD.Input.Ideal.clamp (q z+2) k).value = cap (q z+1) k :=
    Filtered.VCD.Input.Ideal.clamp_value _ _
  simp only [test,eq,First.Meter.run_value,First.Meter.score_value,Diagonal.rejected]

def Timed (i d : Nat) :=
  ∃ v, PolyBound v ∧ ∀ z k, 1 ≤ k → ∀ s, (test D V pw i d z k s).steps ≤ v z

theorem fast (pm : PolyBound m) (pq : PolyBound q) (init : Window.SetupCost D)
    (cheap : Training.Meter.Bounded (fun j ↦ V (Nat.unpair j).1 (Nat.unpair j).2))
    (i d : Nat) : Timed D V pw i d := by
  obtain ⟨p,pp,fee⟩ := init
  obtain ⟨u,pu,cost⟩ := First.Meter.uniform _ pw pm pq cheap (Diagonal.length_poly pm pq i d)
  let clamp := ((PolyBound.const 3).mul (pq.add (PolyBound.const 2))).add (PolyBound.const 1)
  let actors := ((Diagonal.length_poly pm pq i d).add (PolyBound.const 1)).mul
    (pp.add (PolyBound.const 4))
  refine ⟨_,((clamp.add actors).add pu).add (PolyBound.const (i+6)),?_⟩
  intro z k hk s
  let a := (Filtered.VCD.Input.Ideal.clamp (q z+2) k).value
  have ready := Window.unpair (P := fun a j ↦
    (First.Meter.run (V a j) pw (Diagonal.length m q i d) z k s.2).steps ≤ u z)
    (fun j ↦ cost j z k hk s.2) a s.1.val
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add
    (Filtered.VCD.Input.Ideal.clamp_steps _ _)
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (fee a z s.1) 4))) ready) (i+6)

theorem short (pm : PolyBound m) (pb : PolyBound bits) (pq : PolyBound q)
    (pr : PolyBound r) (sw : Lottery.Short w) (i d : Nat) :
    Lottery.Short (fun z ↦ Fintype.card (BatchSeed r bits m q w i d z)) := by
  simp only [BatchSeed,First.Meter.Key,Fintype.card_prod,Fintype.card_fin]
  exact (Private.short pr).mul (First.Meter.short pb pq sw (Diagonal.length_poly pm pq i d))

def Counts : Prop :=
  ∀ d, ∃ i l : Nat, ∀ z ≥ l, ∀ k, 1 ≤ k → k ≤ q z+2 →
    z^(d+2) * (Tally.yes (fun s ↦ (test D V pw i d z k s).value)).card ≤
      Fintype.card (BatchSeed r bits m q w i d z)

theorem pos (r bits m q : Nat → Nat) (pw : ∀ z, 0 < w z) (i d z : Nat) :
    0 < Fintype.card (BatchSeed r bits m q w i d z) := by
  simp only [BatchSeed,First.Meter.Key,Fintype.card_prod,Fintype.card_fin]
  exact Nat.mul_pos (Private.positive r z) (pow_pos (width_pos bits q pw z) _)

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

omit ok pm pq ph in
include src in
theorem measured (i d z k : Nat) :
    Diagonal.miss hh K e L f r F i d z k =
      Tally.portion (fun s ↦ (test D V pw i d z k s).value) := by
  let a := cap (q z+1) k
  let φ := Prod.map (X z) id ∘ ticket (bits z) (w z) (q z+1)
  have law : MeasurePreserving φ (Lottery.AddressSampler.finite (Fin (widthOf bits q w z)))
      (Contact.draw (L z) (bits z) (m z) (q z) (h z)) :=
    ((src z).prod (MeasurePreserving.id _)).comp (finite_ticket _ _ _)
  rw [Private.portion_prod]
  apply congrArg Lottery.Retry.mean
  funext j
  rw [Diagonal.localMiss,Cap.amount,Diagonal.chance_eq law]
  apply congrArg Tally.portion
  funext s
  rw [value]
  rfl

omit ok pm pq ph in
include src in
theorem counts_iff :
    Counts D V pw ↔ Diagonal.Adequate hh K e L f r F := by
  simp only [Counts,Diagonal.Adequate,Accuracy,Residual.magnitude,
    measured hh D V pw src,Risk.numeric _ (pos r bits m q pw _ _ _)]
  constructor
  · intro yes d
    obtain ⟨i,l,ok⟩ := yes d
    refine ⟨i,l,fun z hz k hk ↦ ?_⟩
    have eq : (fun s ↦ (test D V pw i d z k s).value) =
        fun s ↦ (test D V pw i d z (cap (q z+1) k) s).value := by
      funext s
      simp only [value,cap,min_assoc,min_self]
    rw [eq]
    exact ok z hz _ (cap_pos _ hk) (cap_le _ _)
  intro yes d
  obtain ⟨i,l,ok⟩ := yes d
  exact ⟨i,l,fun z hz k hk _ ↦ ok z hz k hk⟩

end Probability

end DiagonalTest

end Proofs.BeeKEM.Security.Live.Phase.Private.Ideal
