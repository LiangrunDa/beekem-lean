module

public import Proofs.BeeKEM.Security.PhaseTrafficClockNameBatchFamily
public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredSelectiveShort

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Traffic.ClockRows.Names

open Wide Wide.Select Wide.Select.Common
open IdealSecret SingleChallenge Batch.Path
open Pack (Feature Serial throughRow)
open Learning.BatchFit.Prune
open Learning.HeldOut (Trace)
open Cost (Tick ViewBound)
open ScanRows.Intervals.Breaks (Truth)
open MeasureTheory Oracle
open Lottery (RawPolicy FlexPolicy)
open FixedCoins (raw flex)
open Sampling (Setup)
open Wide.Select.Meter (Actor)
open Wide.Select.Meter.Actor (originals DerivedCode)
open Filtered.Selective (Attention Observed Rare steps tiny)
open Filtered.Selective.Short (schedule)
variable {P : Nat → Suite} {σ : Nat → Type} {bits m q h W : Nat → Nat} {F : Names.Fields m q W} {r : Nat}
    {hh : ∀ z, 0 < h z} {V : Attention P m q h (fun z ↦ q z+1)}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable (A : Setup P bits)

variable (ok : A.Fast) (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (room : ∀ z, Nat.clog 2 (q z+2) < h z)
    (correct : Negligible A.error) (R : Codes F) (fast : Fast R) (stable : Steady F)

include ok pm pq ph room correct R fast stable

theorem raw_main {Z : RawPolicy P bits m σ} {X : Actor.Original P bits m σ}
    (hk : RandomBits.Unary.HKR A.S A.T q (RandomBits.RoundTrip.includeTest A.T A.e
      (RandomBits.Original.sharedClass A.T (raw (directory bits (fun z ↦ q z+1) pm pq R fast) (schedule q) A.T A.S A.e h Z))))
    (se : RandomBits.Unary.CPA A.S A.T q (Atomic.length P bits)
      (RandomBits.Original.encryptionClass A.T (raw (directory bits (fun z ↦ q z+1) pm pq R fast) (schedule q) A.T A.S A.e h Z)))
    (out : RandomBits.Unary.Root A.S A.T q A.e
      (RandomBits.Original.publicClass A.T (raw (directory bits (fun z ↦ q z+1) pm pq R fast) (schedule q) A.T A.S A.e h Z)))
    (base : Z.base A.e A.fill A.pad) (actor : RawPolicy.Allowed Z q X)
    (aligned : Names.Almost F hh A.K A.e A.S (fun _ ↦ Data.unchanged) (fun z _ ↦ originals q X z) r)
    (reads : Observed (steps q) (fun z _ ↦ originals q X z) V)
    (rare : Rare (steps q) hh A.K A.e A.S (fun _ ↦ Data.unchanged) (fun z _ ↦ originals q X z) V) :
    (UniformSmall (Wide.advantage m q h hh A.K A.e A.S (originals q X)) ∧
      Wide.Reliable m q h hh A.K A.e A.S (originals q X) ∧
      UniformSmall (Growth.rawExcess m q h hh A.K A.e A.S (originals q X))) := by
  have all := Filtered.Selective.raw_main (hh := hh) (D := schedule q) (Z := Z) (X := X)
    (U := Names.base bits (fun z ↦ q z+1) pm pq R fast) A ok pm pq ph (pq.add (PolyBound.const 1))
    room (Grouped.Meter.singles_timely q) (sameTraining bits (fun z ↦ q z+1) pm pq R fast)
    correct tiny hk se out base actor
    (Names.adequate pm pq R fast stable (fun z _ ↦ Actor.originals_limit q X z) tiny aligned) reads
  exact all.mpr (Rare.small _ _ _ _ _ _ _ _ rare)

theorem flex_main {Z : FlexPolicy P bits m q σ} {X : DerivedCode P bits m q σ}
    (hk : RandomBits.Unary.HKR A.S A.T q (RandomBits.RoundTrip.includeTest A.T A.e
      (RandomBits.Tagged.sharedClass A.T (flex (directory bits (fun z ↦ q z+1) pm pq R fast) (schedule q) A.T A.S A.e h Z A.enc))))
    (se : RandomBits.Unary.CPA A.S A.T q (Atomic.length P bits)
      (RandomBits.Tagged.encryptionClass A.T (flex (directory bits (fun z ↦ q z+1) pm pq R fast) (schedule q) A.T A.S A.e h Z A.enc)))
    (base : Z.base A.enc A.fill A.pad) (actor : FlexPolicy.Allowed Z X)
    (aligned : Names.Almost F hh A.K A.e A.S (fun z ↦ Derived.transform (A.enc z) (A.decode z))
      (Actor.tagged X) r)
    (reads : Observed (steps q) (Actor.tagged X) V)
    (rare : Rare (steps q) hh A.K A.e A.S (fun z ↦ Derived.transform (A.enc z) (A.decode z)) (Actor.tagged X) V) :
    (UniformSmall (Derived.advantage m q h hh A.K A.e A.S (Actor.tagged X) A.enc A.decode) ∧
      Derived.Reliable m q h hh A.K A.e A.S (Actor.tagged X) A.enc A.decode ∧
      UniformSmall (Growth.flexExcess m q h hh A.K A.e A.S (Actor.tagged X) A.enc A.decode)) := by
  have all := Filtered.Selective.flex_main (hh := hh) (D := schedule q) (Z := Z) (X := X)
    (U := Names.base bits (fun z ↦ q z+1) pm pq R fast) A ok pm pq ph (pq.add (PolyBound.const 1))
    room (Grouped.Meter.singles_timely q) (sameTraining bits (fun z ↦ q z+1) pm pq R fast)
    correct tiny hk se base actor
    (Names.adequate pm pq R fast stable (Actor.tagged_limit X) tiny aligned) reads
  exact all.mpr (Rare.small _ _ _ _ _ _ _ _ rare)

end Proofs.BeeKEM.Security.Live.Phase.Traffic.ClockRows.Names
