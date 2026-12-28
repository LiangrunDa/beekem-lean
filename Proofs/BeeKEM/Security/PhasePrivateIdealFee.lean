module

public import Proofs.BeeKEM.Security.PhasePrivateIdeal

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

variable {P : Nat → Suite} {bits m q h r : Nat → Nat} {σ : Nat → Type}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]

variable (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (room : ∀ z, Nat.clog 2 (q z+2) < h z) (i d : Nat)
    (A : Original P bits m σ r) (T : Tagged P bits m q σ r)

open Randomize.Meter (total_poly raw_bounded flex_bounded)
open Oracle.RandomBits (clipped)

omit [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK] in
theorem span_short (ok : S.Fast) (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h) :
    Lottery.Short (span S m q h i d) :=
  let pB := Training.count_poly pm pq i d
  (Learning.Meter.short_size
    (Learning.Meter.width_short ok.bits pq ((S.fast ok).short pm pq ph))
      (trials_poly pm pq pB (PolyBound.const 1) d)).mul
      (Phase.Meter.width_short ok.bits pq (PolyBound.const 1).clog_two pB.clog_two)

variable (unit : Nat → Nat)

theorem raw_directory :
    RandomBits.Original.Directory (raw hh S room A unit) (clipped q) := by
  rintro ⟨a,d,b⟩
  apply raw_stable A (rawCode hh S room a d A b) (D := rawBranch hh S a d A b)
  intro j z k _
  have lim := Actor.originals_limit q (fix A j)
  have same := Training.stable (P := P) (h := h) (Training.plans m q a d)
    (Ordinary.table S hh (fun _ ↦ Data.unchanged) (fun z _ ↦ rawPlayer q A j z))
    (S.T.positive m q h) (steps m q a d)
  unfold rawBranch rawTests Randomize.raw
  apply congrArg Phase.collect
  funext t
  exact Cap.raw_audit_eq (Filtered.Direct.cuts q) _ _ hh S.e S.fill S.pad _
    (fun _ _ ↦ rfl) (same t.val) lim b z k

theorem flex_directory :
    RandomBits.Tagged.Directory (flex hh S room T unit) (clipped q) := by
  rintro ⟨a,d,b⟩
  apply flex_stable T (flexCode hh S room a d T b) (D := flexBranch hh S a d T b)
  intro j z k _
  have lim := Actor.tagged_limit (fix T j)
  have same := Training.stable (P := P) (h := h) (Training.plans m q a d)
    (Ordinary.table S hh (fun z ↦ Derived.transform (S.enc z) (S.decode z)) (flexPlayer T j))
    (S.T.positive m q h) (steps m q a d)
  unfold flexBranch flexTests Randomize.flex
  apply congrArg Phase.collect
  funext t
  exact Cap.flex_audit_eq (Filtered.Direct.cuts q) _ _ hh S.e S.enc S.fill S.pad _
    (fun _ _ ↦ rfl) (fun z k ↦ by funext x tag; exact congrFun (same t.val z k) x) lim b z k

variable (b : Bool) (ok : S.Fast) (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)

include ok pm pq ph

theorem raw_inner (active : RawFast q A) :
    ∃ v, PolyBound v ∧ ∀ j, Compile.Original.Bounded (rawCode hh S room i d A b j) v := by
  let Y := fun j ↦ plainTrace S hh room (fix A j)
  have source := S.fast ok
  obtain ⟨u,pu,fee⟩ := active.fixed
  have cheap : Training.Meter.Bounded Y :=
    Training.Meter.simulate_uniform _ _ _ _ _ _ _ _ _ ok.bits pm pq ph
      (source.program pm pq ph) ⟨u,pu,fun j ↦ Lottery.Audit.original_price (fee j)⟩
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
  intro j
  exact raw_bounded (Filtered.Direct.schedule q) _ (mode _ _ _) hh S.e S.fill S.pad
    (fix A j) b (fun _ ↦ rfl) schedule (table j) (fun _ _ _ _ _ ↦ le_rfl) (fee j)

theorem flex_inner (active : FlexFast T) :
    ∃ v, PolyBound v ∧ ∀ j, Flex.Machine.Bounded (flexCode hh S room i d T b j) v := by
  let Y := fun j ↦ derivedTrace S hh room (fix T j)
  have source := S.fast ok
  obtain ⟨u,pu,fee⟩ := active.fixed
  have cheap : Training.Meter.Bounded Y :=
    Training.Meter.simulate_uniform _ _ _ _ _ _ _ _ _ ok.bits pm pq ph
      (source.program pm pq ph) ⟨u,pu,fee⟩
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
  intro j
  exact flex_bounded (Filtered.Direct.schedule q) _ (mode _ _ _) hh S.e S.enc S.fill S.pad
    (fix T j) b (fun _ ↦ rfl) schedule (table j) (fun _ _ _ _ _ ↦ le_rfl) (fee j)

end Proofs.BeeKEM.Security.Live.Phase.Private.Ideal
