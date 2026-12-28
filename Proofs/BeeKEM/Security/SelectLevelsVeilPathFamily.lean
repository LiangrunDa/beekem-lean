module

public import Proofs.BeeKEM.Security.SelectLevelsVeilPaths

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

namespace Paths

open Phase.Private.Single
open Phase.Private.Window
open Phase.Private.Window.Sampler.Bucket (half)
open Phase.Private.Binary.Universal (freeze freeze_raw freeze_flex)

variable {r s t : Nat → Nat} {τ υ X I : Nat → Type}
    {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}
    {B : Tagged P bits m q τ s} {C : Phase.Private.Original P bits m τ s}
    {E : Tagged P bits m q υ t} {H : Phase.Private.Original P bits m υ t}

def FlexFrom (T : Tagged P bits m q σ r) (B : Tagged P bits m q τ s) :=
  ∀ z j, ∃ i, ∀ ids y, From (flexPlayer T i z ids y) (flexPlayer B j z ids y)

def RawFrom (q : Nat → Nat) (A : Phase.Private.Original P bits m σ r)
    (C : Phase.Private.Original P bits m τ s) :=
  ∀ z j, ∃ i, ∀ y, From (rawPlayer q A i z y) (rawPlayer q C j z y)

theorem FlexFrom.trans (left : FlexFrom T B) (right : FlexFrom B E) : FlexFrom T E := by
  intro z j
  obtain ⟨i,f⟩ := right z j
  obtain ⟨v,g⟩ := left z i
  exact ⟨v,fun _ _ ↦ (g _ _).trans (f _ _)⟩

theorem RawFrom.trans (left : RawFrom q A C) (right : RawFrom q C H) : RawFrom q A H := by
  intro z j
  obtain ⟨i,f⟩ := right z j
  obtain ⟨v,g⟩ := left z i
  exact ⟨v,fun _ ↦ (g _).trans (f _)⟩

theorem FlexFrom.never (sub : FlexFrom T B)
    (ok : ∀ z i ids, NeverCompromise (flexPlayer T i z ids)) :
    ∀ z j ids, NeverCompromise (flexPlayer B j z ids) := by
  intro z j ids y
  obtain ⟨i,f⟩ := sub z j
  exact (f ids y).never (ok z i ids y)

theorem RawFrom.never (sub : RawFrom q A C)
    (ok : ∀ z i, NeverCompromise (rawPlayer q A i z)) :
    ∀ z j, NeverCompromise (rawPlayer q C j z) := by
  intro z j y
  obtain ⟨i,f⟩ := sub z j
  exact (f y).never (ok z i y)

theorem flex_route [∀ z, DecidableEq (I z)] (F : Route.Plans P bits m X I) (d : ∀ z, I z) :
    FlexFrom T (Route.flex F d T) := by
  intro z j
  refine ⟨j,fun ids y ↦ ?_⟩
  rw [Route.flex_player]
  exact routed _ _ _ _

theorem raw_route [∀ z, DecidableEq (I z)] (F : Route.Plans P bits m X I) (d : ∀ z, I z) :
    RawFrom q A (Route.raw F d q A) := by
  intro z j
  refine ⟨j,fun y ↦ ?_⟩
  rw [Route.raw_player]
  exact routed _ _ _ _

variable (s w : Nat → Nat) (j : ∀ z, Fin (Phase.Private.count (Extra.width r (coins bits q)) z))

theorem flex_pin :
    FlexFrom T (pin s (freeze q w (Single.flex T)) j) := by
  intro z a
  refine ⟨(Extra.unpack r (coins bits q) z (j z).val).1.val,fun ids y ↦ ?_⟩
  unfold flexPlayer Actor.tagged
  rw [pin_fix,fix_eq,fix_eq]
  simp only [freeze,Single.flex,Phase.Meter.marked_value]
  exact stage _ _ _ _ _

theorem raw_pin :
    RawFrom q A (pin s (freeze q w (Single.raw q A)) j) := by
  intro z a
  refine ⟨(Extra.unpack r (coins bits q) z (j z).val).1.val,fun y ↦ ?_⟩
  unfold rawPlayer Actor.originals
  rw [pin_fix,fix_eq,fix_eq]
  simp only [freeze,Single.raw,Phase.Meter.staged_value]
  exact stage _ _ _ _ _

end Paths

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
