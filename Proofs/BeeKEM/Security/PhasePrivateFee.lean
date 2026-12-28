module

public import Proofs.BeeKEM.Security.PhasePrivateDirectory

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Private

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select
open Lottery.AddressSampler (rank encode encode_value encode_steps finite finite_preserving)
open Lottery.Retry (mean)
open Wide.Select.Meter (Actor)
open Cost (Tick)
open Residual (Amount)

open Randomize (product)
open Common
open Oracle
open Phase.Meter (rawCollect flexCollect rawCollect_steps flexCollect_steps)

open Learning Learning.BatchFit Learning.BatchFit.Prune
open Sampling (Setup)
open Learning.BatchFit.Prune.FixedCoins (Algorithm Algorithms)
open Phase.Auto (Cuts)
open Grouped.Meter (Schedules Timely)
open Wide.Select.Meter.Actor (originals tagged)
open Randomize.Meter (Mode)
open Joint.Meter (simulate)
open Learning.Meter (every_valid)

variable {P : Nat → Suite} {bits m q h N r : Nat → Nat} {σ : Nat → Type}
    {J : Cuts q N} {ι : Type*}

def RawFast (q : Nat → Nat) (A : Original P bits m σ r) :=
  Fast A ∧ ∃ u, PolyBound u ∧ ∀ z i, (A z i).value.Within (q z+1) (u z)

def FlexFast (T : Tagged P bits m q σ r) :=
  Fast T ∧ ∃ u, PolyBound u ∧ ∀ z i, Actor.Fits (T z i).value (u z)

theorem RawFast.fixed {A : Original P bits m σ r} (fast : RawFast q A) :
    ∃ u, PolyBound u ∧ ∀ i, Actor.RawPrice q u (fix A i) := by
  obtain ⟨u,pu,p⟩ := fast.2
  exact ⟨u,pu,fun _ z ↦ p z _⟩

theorem FlexFast.fixed {T : Tagged P bits m q σ r} (fast : FlexFast T) :
    ∃ u, PolyBound u ∧ ∀ i, Actor.FlexPrice u (fix T i) := by
  obtain ⟨u,pu,p⟩ := fast.2
  exact ⟨u,pu,fun _ z ↦ p z _⟩

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]

variable (D : Schedules J) (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (room : ∀ z, Nat.clog 2 (q z+2) < h z) (c : Algorithm bits m q N) (d : Nat)
    (A : Original P bits m σ r) (T : Tagged P bits m q σ r)

variable (ok : S.Fast) (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (pn : Lottery.Short N) (load : Timely D)

open Joint.Meter (plainTrace taggedTrace)
open Randomize.Meter (total_poly raw_bounded flex_bounded)

include ok pm pq ph pn load

theorem raw_inner (active : RawFast q A) :
    ∃ v, PolyBound v ∧ ∀ i, Compile.Original.Bounded (rawCode D hh S room c d A i) v := by
  let Y := fun i ↦ plainTrace D S.T hh S.fill S.pad S.consistent
    (S.law.exact m q h S.independent) room S.e (fix A i)
  have source := S.fast ok
  obtain ⟨u,pu,fee⟩ := active.fixed
  have cheap : FastPairs Y := by
    exact simulate_fast _ _ _ _ _ _ _ _ _ _ ok.bits pn pm pq ph (source.program pm pq ph)
      ⟨u,pu,fun i ↦ Lottery.Audit.original_price (fee i)⟩ load
  have pt := trials_poly pm pq c.few c.small d
  have short := Learning.Meter.short_size
    (Learning.Meter.width_short ok.bits pq (source.short pm pq ph)) pt
  obtain ⟨v,pv,table⟩ := train_fast P h c.run Y (width_pos bits q (S.T.positive m q h))
    pm pq pt c.few c.small.clog_two c.fast cheap
  obtain ⟨b,pb,schedule⟩ := load
  refine ⟨_,total_poly false ok.bits pm pq ph pn c.few short pb pu pv (PolyBound.const 0),?_⟩
  intro i
  exact raw_bounded D _ (Mode.score (C := fun _ _ _ _ ↦ false)) hh S.e S.fill S.pad
    (fix A i) false (by simp) schedule (table i) (fun _ _ _ _ _ ↦ le_rfl) (fee i)

theorem flex_inner (active : FlexFast T) :
    ∃ v, PolyBound v ∧ ∀ i, Flex.Machine.Bounded (flexCode D hh S room c d T i) v := by
  let Y := fun i ↦ taggedTrace D S.T hh S.fill S.pad S.consistent
    (S.law.exact m q h S.independent) room S.enc S.parse (fix T i)
  have source := S.fast ok
  obtain ⟨u,pu,fee⟩ := active.fixed
  have cheap : FastPairs Y := by
    exact simulate_fast _ _ _ _ _ _ _ _ _ _ ok.bits pn pm pq ph (source.program pm pq ph)
      ⟨u,pu,fee⟩ load
  have pt := trials_poly pm pq c.few c.small d
  have short := Learning.Meter.short_size
    (Learning.Meter.width_short ok.bits pq (source.short pm pq ph)) pt
  obtain ⟨v,pv,table⟩ := tagged_fast P h c.run Y (width_pos bits q (S.T.positive m q h))
    pm pq pt c.few c.small.clog_two c.fast cheap
  obtain ⟨b,pb,schedule⟩ := load
  refine ⟨_,total_poly false ok.bits pm pq ph pn c.few short pb pu pv (PolyBound.const 0),?_⟩
  intro i
  exact flex_bounded D _ (Mode.score (C := fun _ _ _ _ ↦ false)) hh S.e S.enc S.fill S.pad
    (fix T i) false (by simp) schedule (table i) (fun _ _ _ _ _ ↦ le_rfl) (fee i)

end Proofs.BeeKEM.Security.Live.Phase.Private
