module

public import Proofs.BeeKEM.Security.SelectLevelsFoldMarkEndpoint

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (Program Programs clipped clipped_le clipped_pos)
open Levels.Online
open Phase.Learning.Meter (Generator)

open Varying (height poly_height)
open Registration
open Phase.Private.Binary.Universal (freeze freeze_raw freeze_flex)
open Phase.Private.Window.Sampler.Bucket (half)
open Family.Policies

variable {r : Nat → Nat}

open Pinned (Schedule)
open Pinned.Ancestry (Tokens)
open Spot (component variation Score Additive)
open FinalTests (event)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

open Pinned.Ancestry (audit groups decode stamp)

variable {hh : ∀ z, 0 < h z} {S : Setup P bits}
    (pm : PolyBound m) (pq : PolyBound q)

theorem flex_extract (a : TaggedRun P bits m q) :
    ∃ (j : Tokens m q) (c : TaggedRun P bits m q),
      c.flags = a.flags ∧ c.C.d = a.C.d ∧ FlexMarked hh S c j ∧
      ∀ z, magnitude (flexEvent hh S a.C (event (audit pm pq a.C.d))) z 1 ≤
        ((groups pm pq).size z : ℝ≥0∞) * flexKI S hh c.C.player z 1 := by
  obtain ⟨j,top⟩ := largest (audit pm pq a.C.d) a.C.d (groups pm pq)
    (flexScore hh S a.C) (flex_additive hh S a.C)
  let u := stamp pm pq a.C.d j
  let c := a.restrict pq u
  refine ⟨decode pm pq j,c,rfl,rfl,flex_marked ?_,fun z ↦ ?_⟩
  · exact Pinned.Ancestry.flex_witnessed pm pq (first q) j c.C
      (Pinned.flex_same pq (first q) u a.C)
  have rate : flexKI S hh c.C.player z 1 =
      ENNReal.ofReal |component a.C.d (event (audit pm pq a.C.d)) (groups pm pq)
        (flexScore hh S a.C) z 1 (j z)| := by
    change flexKI S hh (Pinned.selectFlex pq (first q) u a.C).player z ((first q).win z) = _
    rw [Pinned.flex_rate,show u = Pinned.cell a.C.d (groups pm pq) (audit pm pq a.C.d) j from rfl,
      magnitude,flexEvent,Pinned.event_cell]
    rfl
  rw [rate]
  exact top z

theorem raw_extract (a : PlainRun P bits m q) :
    ∃ (j : Tokens m q) (c : PlainRun P bits m q),
      c.flags = a.flags ∧ c.C.d = a.C.d ∧ RawMarked hh S c j ∧
      ∀ z, magnitude (rawEvent hh S a.C (event (audit pm pq a.C.d))) z 1 ≤
        ((groups pm pq).size z : ℝ≥0∞) * rawKI S hh c.C.player q z 1 := by
  obtain ⟨j,top⟩ := largest (audit pm pq a.C.d) a.C.d (groups pm pq)
    (rawScore hh S a.C) (raw_additive hh S a.C)
  let u := stamp pm pq a.C.d j
  let c := a.restrict pq u
  refine ⟨decode pm pq j,c,rfl,rfl,raw_marked ?_,fun z ↦ ?_⟩
  · exact Pinned.Ancestry.raw_witnessed pm pq (first q) j c.C
      (Pinned.raw_same pq (first q) u a.C)
  have rate : rawKI S hh c.C.player q z 1 =
      ENNReal.ofReal |component a.C.d (event (audit pm pq a.C.d)) (groups pm pq)
        (rawScore hh S a.C) z 1 (j z)| := by
    change rawKI S hh (Pinned.selectRaw pq (first q) u a.C).player q z ((first q).win z) = _
    rw [Pinned.raw_rate,show u = Pinned.cell a.C.d (groups pm pq) (audit pm pq a.C.d) j from rfl,
      magnitude,rawEvent,Pinned.event_cell]
    rfl
  rw [rate]
  exact top z

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
