module

public import Proofs.BeeKEM.Security.SelectLevelsSweepSplit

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

open Registration

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z)
    (ok : S.Fast) (small : Negligible S.honestError)

include pm pq room ok

open Attention (Isolated remaining SlowSmall OftenSmall)

omit pm pq room ok in
theorem WindowSmall.plus {u v : Amount} (first : WindowSmall q u) (second : WindowSmall q v) :
    WindowSmall q (fun z k ↦ u z k + v z k) := by
  refine (window_iff q _).mp (((window_iff q _).mpr first).add
    ((window_iff q _).mpr second) |>.mono fun z k _ ↦ ?_)
  simp only [magnitude,← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (abs_add_le _ _)

section
variable (T : FlexCase P bits m q)
    (secure : WithRegistration S q reveal (flexGreedy pq hh S T))
include secure

theorem flex_greedy_player_iff :
    UniformSmall (flexKI S hh T.player) ↔
      OftenSmall q (fun R ↦ flexPair hh S T (remaining (flexLaw hh S T) T.d R)) := by
  obtain ⟨core,sparse⟩ := (withRegistration_iff ok.bits).mp secure
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.flex_eq,(flex_pair_close pm pq room ok T sparse (Checks.of_core core)).iff_often]

theorem flex_greedy_player_slow :
    UniformSmall (flexKI S hh T.player) ↔
      SlowSmall q (fun R ↦ flexPair hh S T (remaining (flexLaw hh S T) T.d R)) := by
  obtain ⟨core,sparse⟩ := (withRegistration_iff ok.bits).mp secure
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.flex_eq,(flex_pair_close pm pq room ok T sparse (Checks.of_core core)).iff_slow]

theorem flex_of_isolated
    (all : ∀ p, Isolated bits T.d (flexMass hh S T) p → WindowSmall q (flexPair hh S T p)) :
    UniformSmall (flexKI S hh T.player) := by
  refine (flex_greedy_player_iff pm pq room ok T secure).mpr fun U rise ↦ ?_
  exact ⟨U,rise,fun _ ↦ le_rfl,all _
    (((flex_compares hh S T).isolated pm pq).mp (Attention.diffuse_remaining _ _ rise))⟩

theorem flex_greedy_player
    (good : SmallOn bits (flexMass hh S T (exceptFor (reviewed T.d))))
    (quiet : ∀ p, Isolated bits T.d (flexMass hh S T) p → WindowSmall q (flexEvent hh S T p)) :
    UniformSmall (flexKI S hh T.player) := by
  have sparse := ((withRegistration_iff ok.bits).mp secure).2
  exact flex_of_isolated pm pq room ok T secure fun p iso ↦
    (flex_of_on T ((reviewed_sub T.d).flex_on pm pq room sparse T good)).plus (quiet p iso)

end

section
variable (A : RawCase P bits m q)
    (secure : WithRegistration S q reveal (rawGreedy pq hh S A))
    (extra : ∀ b, RandomBits.Unary.Root S.S S.T q S.e (greedyRoot pq hh S A b))
include secure extra

theorem raw_greedy_player_iff :
    UniformSmall (rawKI S hh A.player q) ↔
      OftenSmall q (fun R ↦ rawPair hh S A (remaining (rawLaw hh S A) A.d R)) := by
  obtain ⟨core,sparse⟩ := (withRegistration_iff ok.bits).mp secure
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.raw_eq,(raw_pair_close pm pq room ok A sparse (Checks.of_core core) extra).iff_often]

theorem raw_greedy_player_slow :
    UniformSmall (rawKI S hh A.player q) ↔
      SlowSmall q (fun R ↦ rawPair hh S A (remaining (rawLaw hh S A) A.d R)) := by
  obtain ⟨core,sparse⟩ := (withRegistration_iff ok.bits).mp secure
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.raw_eq,(raw_pair_close pm pq room ok A sparse (Checks.of_core core) extra).iff_slow]

theorem raw_of_isolated
    (all : ∀ p, Isolated bits A.d (rawMass hh S A) p → WindowSmall q (rawPair hh S A p)) :
    UniformSmall (rawKI S hh A.player q) := by
  refine (raw_greedy_player_iff pm pq room ok A secure extra).mpr fun U rise ↦ ?_
  exact ⟨U,rise,fun _ ↦ le_rfl,all _
    (((raw_compares hh S A).isolated pm pq).mp (Attention.diffuse_remaining _ _ rise))⟩

theorem raw_greedy_player
    (good : SmallOn bits (rawMass hh S A (exceptFor (reviewed A.d))))
    (quiet : ∀ p, Isolated bits A.d (rawMass hh S A) p → WindowSmall q (rawEvent hh S A p)) :
    UniformSmall (rawKI S hh A.player q) := by
  have sparse := ((withRegistration_iff ok.bits).mp secure).2
  exact raw_of_isolated pm pq room ok A secure extra fun p iso ↦
    (raw_of_on A ((reviewed_sub A.d).raw_on pm pq room sparse A good)).plus (quiet p iso)

end

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
