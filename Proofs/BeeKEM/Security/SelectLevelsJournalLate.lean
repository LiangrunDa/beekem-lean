module

public import Proofs.BeeKEM.Security.SelectLevelsJournalSupport

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (clipped clipped_le clipped_pos)
open Varying (height poly_height)

namespace Pinned

open EndFilter (Test wrap scored)
open Attention (Law eligible serves remaining sweep missed Single)
open FinalTests (event overdueTest missedTest)

variable {d : Target.Selectors m q} {u v : Spot.Test m q} {w : Nat → Nat} {z k a b : Nat}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {p : PublicEvent m}

open Registration

variable (pm : PolyBound m) (pq : PolyBound q)

variable {s : Schedule q} {j : Ancestry.Tokens m q}

omit [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins] in
theorem Ancestry.flex_support {T : FlexCase P bits m q}
    (yes : Ancestry.FlexWitnessed hh S s j T) :
    FlexSupport hh S s T (FinalTests.event (overdueTest pm pq T.d)) := by
  intro z b ω
  have run := Replay.Script.endpoint (Varying.positive q z) (space q z)
    (generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z)) (Derived.transform (S.enc z) (S.decode z))
    (fun x ↦ flexPlayer T.player 0 z (Derived.tags x))
    (fun x ↦ Actor.tagged_limit (fix T.player 0) z (Derived.tags x))
    (s.win z) b ω
  refine ⟨fun good ↦ ?_,fun hit ↦ hit.1⟩
  obtain ⟨hit,report⟩ := yes z b ω good
  exact (Grow.audit_iff _ _ _ _ (FinalTests.anchor_bound run)).mpr (report.denied hit)

theorem flex_late_iff : FlexLate pm pq hh S ↔ FlexAncestors hh S m q := by
  constructor
  · intro all s j T yes
    let u := overdueTest pm pq T.d
    have low := all s (selectFlex pq s u T) (flex_same pq s u T)
    refine low.mono fun z ↦ ?_
    rw [(Ancestry.flex_support pm pq yes).rate,flex_rate]
  intro all s T only
  obtain ⟨ε,small,le⟩ := flex_from_cells pq (flex_ancestor_cells pm pq all) T
  refine small.mono fun z ↦ ?_
  rw [flex_fixed s hh S T only,magnitude,
    (FinalTests.overdue_iff pm pq T.d).flex_exact T (s.pos z) (s.cap z),
    ← (Ancestry.real pm pq T.d).flex_exact T (s.pos z) (s.cap z)]
  exact le _ _ (s.pos z) (s.cap z)

omit [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins] in
theorem Ancestry.raw_support {A : RawCase P bits m q}
    (yes : Ancestry.RawWitnessed hh S s j A) :
    RawSupport hh S s A (FinalTests.event (overdueTest pm pq A.d)) := by
  intro z b ω
  have run := Replay.Script.endpoint (Varying.positive q z) (space q z)
    (generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z)) Data.unchanged
    (fun _ ↦ rawPlayer q A.player 0 z)
    (fun _ ↦ Actor.originals_limit q (fix A.player 0) z)
    (s.win z) b ω
  refine ⟨fun good ↦ ?_,fun hit ↦ hit.1⟩
  obtain ⟨hit,report⟩ := yes z b ω good
  exact (Grow.audit_iff _ _ _ _ (FinalTests.anchor_bound run)).mpr (report.denied hit)

theorem raw_late_iff : RawLate pm pq hh S ↔ RawAncestors hh S m q := by
  constructor
  · intro all s j A yes
    let u := overdueTest pm pq A.d
    have low := all s (selectRaw pq s u A) (raw_same pq s u A)
    refine low.mono fun z ↦ ?_
    rw [(Ancestry.raw_support pm pq yes).rate,raw_rate]
  intro all s A only
  obtain ⟨ε,small,le⟩ := raw_from_cells pq (raw_ancestor_cells pm pq all) A
  refine small.mono fun z ↦ ?_
  rw [raw_fixed s hh S A only,magnitude,
    (FinalTests.overdue_iff pm pq A.d).raw_exact A (s.pos z) (s.cap z),
    ← (Ancestry.real pm pq A.d).raw_exact A (s.pos z) (s.cap z)]
  exact le _ _ (s.pos z) (s.cap z)

end Pinned

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
