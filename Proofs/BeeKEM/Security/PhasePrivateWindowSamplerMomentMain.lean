module

public import Proofs.BeeKEM.Security.PhasePrivateWindowSamplerMoment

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

namespace Sampler

variable (G : Sampler m q r s L W) (d : Nat → Nat)
    (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (X Y : Nat → Derived.Actors P bits m q)
    (A : Original P bits m σ r) (T : Tagged P bits m q σ r)

open Lottery.Retry (hits Dense)
open Counting.Moment (Weight high Bound Tail)

namespace Moment

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable (room : ∀ z, Nat.clog 2 (q z+2) < h z) (ok : S.Fast)
    (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h) (pr : PolyBound r)

include room ok pm pq ph pr

variable (ps : PolyBound s) (pL : PolyBound L) (ready : G.Fast)

include ps pL ready

theorem raw_main (correct : Negligible S.error) (active : RawFast q A)
    (valid : ∀ i, ∃ unit, PolyBound unit ∧
      (G.plan (threshold i) (threshold_pos i)).RawInputs hh S (Extra.expand (extra s i) A) unit)
    (fit : Adequate G hh S (fun _ ↦ Data.unchanged) (fun j z _ ↦ rawPlayer q A j z)) :
    RawSecure hh S A q := by
  apply Options.raw_main hh S A room ok pm pq ph pr correct active
  intro i
  obtain ⟨b,acc⟩ := fit i
  obtain ⟨unit,pu,v⟩ := valid b
  refine ⟨options G ps pL ready b pu,v,?_⟩
  exact (G.at_iff (threshold b) hh S (fun _ ↦ Data.unchanged)
    (fun j z _ ↦ rawPlayer q A j z) (fun j z _ ↦ Actor.originals_limit q (fix A j) z) i).mpr acc

theorem flex_main (correct : Negligible S.error) (active : FlexFast T)
    (valid : ∀ i, ∃ unit, PolyBound unit ∧
      (G.plan (threshold i) (threshold_pos i)).FlexInputs hh S (Extra.expand (extra s i) T) unit)
    (fit : Adequate G hh S (fun z ↦ Derived.transform (S.enc z) (S.decode z)) (flexPlayer T)) :
    FlexSecure hh S T := by
  apply Options.flex_main hh S T room ok pm pq ph pr correct active
  intro i
  obtain ⟨b,acc⟩ := fit i
  obtain ⟨unit,pu,v⟩ := valid b
  refine ⟨options G ps pL ready b pu,v,?_⟩
  exact (G.at_iff (threshold b) hh S (fun z ↦ Derived.transform (S.enc z) (S.decode z))
    (flexPlayer T) (fun j ↦ Actor.tagged_limit (fix T j)) i).mpr acc

end Moment

end Sampler

end Proofs.BeeKEM.Security.Live.Phase.Private.Window
