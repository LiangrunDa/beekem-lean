module

public import Proofs.BeeKEM.Security.SelectLevelsBandsGame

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

namespace Gap

open Replay.Nearby (Near)
variable {R : Nat → Nat} {C : References m q} {G : Grouping m q} {r l : Nat}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {p : PublicEvent m}

variable (pm : PolyBound m) (pq : PolyBound q)

variable {s : Schedule q} {j : Keys G r l}

omit [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins] in
theorem flex_support {T : FlexCase P bits m q} (yes : FlexMarked hh S s C R j T) :
    FlexSupport hh S s T (FinalTests.event (eligibleTest pm pq T.d)) := by
  intro z b ω
  refine ⟨fun good ↦ ?_,fun hit ↦ hit.1⟩
  have ok := (yes z b ω good).1
  exact (FinalTests.eligible_iff pm pq T.d z (s.win z) (s.pos z) (s.cap z) _ ok.2.1).mpr ok

def FlexCheck (hh : ∀ z, 0 < h z) (S : Setup P bits) (d : Target.Selectors m q)
    (s : Schedule q) (C : References m q) (R : Nat → Nat) (G : Grouping m q) (r l a b : Nat) :=
  ∀ (j : Keys G r l) (T : FlexCase P bits m q), T.d = d →
    FlexMarked hh S s C R j T → FlexHoldout hh S s T a b → Precise s a (flexKI S hh T.player)

theorem flex_universal_check (ok : FlexThin pm pq hh S) (d : Target.Selectors m q)
    (s : Schedule q) (a : Nat) :
    ∃ b : Nat, ∀ C R G r l, FlexCheck hh S d s C R G r l a b := by
  obtain ⟨b,all⟩ := ok d s a
  refine ⟨b,fun C R G r l j T eq mark low ↦ ?_⟩
  subst d
  let u := eligibleTest pm pq T.d
  have thin := flex_holdout_spread low (r := b) (by omega)
  have thin' := LocalCells.spread_mono (u := u) thin (flex_weight pq s hh S T u)
  obtain ⟨z,le⟩ := all (selectFlex pq s u T) rfl (flex_same pq s u T) thin'
  refine ⟨z,fun w hw ↦ ?_⟩
  have good := le w hw
  rw [flex_rate] at good
  rw [(flex_support pm pq mark).rate]
  exact good

omit [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins] in
theorem raw_support {A : RawCase P bits m q} (yes : RawMarked hh S s C R j A) :
    RawSupport hh S s A (FinalTests.event (eligibleTest pm pq A.d)) := by
  intro z b ω
  refine ⟨fun good ↦ ?_,fun hit ↦ hit.1⟩
  have ok := (yes z b ω good).1
  exact (FinalTests.eligible_iff pm pq A.d z (s.win z) (s.pos z) (s.cap z) _ ok.2.1).mpr ok

def RawCheck (hh : ∀ z, 0 < h z) (S : Setup P bits) (d : Target.Selectors m q)
    (s : Schedule q) (C : References m q) (R : Nat → Nat) (G : Grouping m q) (r l a b : Nat) :=
  ∀ (j : Keys G r l) (A : RawCase P bits m q), A.d = d →
    RawMarked hh S s C R j A → RawHoldout hh S s A a b → Precise s a (rawKI S hh A.player q)

theorem raw_universal_check (ok : RawThin pm pq hh S) (d : Target.Selectors m q)
    (s : Schedule q) (a : Nat) :
    ∃ b : Nat, ∀ C R G r l, RawCheck hh S d s C R G r l a b := by
  obtain ⟨b,all⟩ := ok d s a
  refine ⟨b,fun C R G r l j A eq mark low ↦ ?_⟩
  subst d
  let u := eligibleTest pm pq A.d
  have thin := raw_holdout_spread low (r := b) (by omega)
  have thin' := LocalCells.spread_mono (u := u) thin (raw_weight pq s hh S A u)
  obtain ⟨z,le⟩ := all (selectRaw pq s u A) rfl (raw_same pq s u A) thin'
  refine ⟨z,fun w hw ↦ ?_⟩
  have good := le w hw
  rw [raw_rate] at good
  rw [(raw_support pm pq mark).rate]
  exact good

end Gap

end Pinned

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
