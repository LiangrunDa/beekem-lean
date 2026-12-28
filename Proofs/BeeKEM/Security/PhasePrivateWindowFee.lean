module

public import Proofs.BeeKEM.Security.PhasePrivateWindowCap
public import Mathlib.Data.Nat.Pairing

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

variable {P : Nat → Suite} {bits m q h r : Nat → Nat} {σ : Nat → Type}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]

variable (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (room : ∀ z, Nat.clog 2 (q z+2) < h z) (i d : Nat)
    (A : Nat → Original P bits m σ r) (T : Nat → Tagged P bits m q σ r)

open Oracle.RandomBits (clipped)

open Randomize.Meter (total_poly raw_bounded flex_bounded)

variable (b : Bool) (ok : S.Fast) (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)

theorem unpair {P : Nat → Nat → Prop} (ok : ∀ j, P (Nat.unpair j).1 (Nat.unpair j).2)
    (a j : Nat) : P a j := by
  have h := ok (Nat.pair a j)
  rw [Nat.unpair_pair] at h
  exact h

include ok pm pq ph

theorem raw_inner (active : RawReady q A) :
    ∃ v, PolyBound v ∧ ∀ j, Compile.Original.Bounded (rawCode hh S room i d A b j) v := by
  let Y := fun j ↦ plainTrace S hh room (fix (A (Nat.unpair j).1) (Nat.unpair j).2)
  have source := S.fast ok
  obtain ⟨u,pu,fee⟩ := active.fixed
  have cheap : Training.Meter.Bounded Y :=
    Training.Meter.simulate_uniform _ _ _ _ _ _ _ _ _ ok.bits pm pq ph
      (source.program pm pq ph) ⟨u,pu,fun j ↦ Lottery.Audit.original_price (fee (Nat.unpair j).1 (Nat.unpair j).2)⟩
  have pB := Training.count_poly pm pq i d
  have pt := trials_poly pm pq pB (PolyBound.const 1) d
  have short := Learning.Meter.short_size
    (Learning.Meter.width_short ok.bits pq (source.short pm pq ph)) pt
  obtain ⟨v,pv,table⟩ := Training.Meter.raw_uniform P h
    (Training.codes bits m q i d) Y (S.T.positive m q h) pm pq pt pB (PolyBound.const 1).clog_two
    (Training.fast bits pm pq i d) cheap
  obtain ⟨p,pp,schedule⟩ := Grouped.Meter.whole_timely q
  refine ⟨_,total_poly b ok.bits pm pq ph (PolyBound.const 1).clog_two pB short pp pu pv
    (PolyBound.const 1),?_⟩
  intro j z k hk
  let a := clipped q z k
  have fit := unpair (P := fun a j ↦ Randomize.Meter.RawWithin
    (Training.Meter.raw P h (Training.codes bits m q i d)
      (plainTrace S hh room (fix (A a) j)) (S.T.positive m q h) (steps m q i d)) v)
    table a j
  exact raw_bounded (Filtered.Direct.schedule q) _ (mode _ _ _) hh S.e S.fill S.pad
    (fix (A a) j) b (fun _ ↦ rfl) schedule fit (fun _ _ _ _ _ ↦ le_rfl) (fee a j) z k hk

theorem flex_inner (active : FlexReady T) :
    ∃ v, PolyBound v ∧ ∀ j, Flex.Machine.Bounded (flexCode hh S room i d T b j) v := by
  let Y := fun j ↦ derivedTrace S hh room (fix (T (Nat.unpair j).1) (Nat.unpair j).2)
  have source := S.fast ok
  obtain ⟨u,pu,fee⟩ := active.fixed
  have cheap : Training.Meter.Bounded Y :=
    Training.Meter.simulate_uniform _ _ _ _ _ _ _ _ _ ok.bits pm pq ph
      (source.program pm pq ph) ⟨u,pu,fun j ↦ fee (Nat.unpair j).1 (Nat.unpair j).2⟩
  have pB := Training.count_poly pm pq i d
  have pt := trials_poly pm pq pB (PolyBound.const 1) d
  have short := Learning.Meter.short_size
    (Learning.Meter.width_short ok.bits pq (source.short pm pq ph)) pt
  obtain ⟨v,pv,table⟩ := Training.Meter.flex_uniform P h
    (Training.codes bits m q i d) Y (S.T.positive m q h) pm pq pt pB (PolyBound.const 1).clog_two
    (Training.fast bits pm pq i d) cheap
  obtain ⟨p,pp,schedule⟩ := Grouped.Meter.whole_timely q
  refine ⟨_,total_poly b ok.bits pm pq ph (PolyBound.const 1).clog_two pB short pp pu pv
    (PolyBound.const 1),?_⟩
  intro j z k hk
  let a := clipped q z k
  have fit := unpair (P := fun a j ↦ Randomize.Meter.FlexWithin
    (Training.Meter.flex P h (Training.codes bits m q i d)
      (derivedTrace S hh room (fix (T a) j)) (S.T.positive m q h) (steps m q i d)) v)
    table a j
  exact flex_bounded (Filtered.Direct.schedule q) _ (mode _ _ _) hh S.e S.enc S.fill S.pad
    (fix (T a) j) b (fun _ ↦ rfl) schedule fit (fun _ _ _ _ _ ↦ le_rfl) (fee a j) z k hk

end Proofs.BeeKEM.Security.Live.Phase.Private.Window
