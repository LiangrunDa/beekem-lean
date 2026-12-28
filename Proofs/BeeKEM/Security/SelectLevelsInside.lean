module

public import Proofs.BeeKEM.Security.SelectLevelsInterior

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
open Oracle.RandomBits (Program Programs clipped clipped_le clipped_pos)
open Wide.Select.Meter (Classifier)
open Phase.Learning.Meter (Generator)

def Inside (d : Target.Selectors m q) (p : Nat → Nat → ℝ≥0∞) : Prop :=
  ∀ a : Nat, ∃ l, ∀ z ≥ l, Interior (d z) → ∀ k, 1 ≤ k → (z : ℝ≥0∞)^a * p z k ≤ 1

theorem inside_iff {d : Target.Selectors m q} {p r : Amount} (close : Residual.Close p r)
    (out : ∀ z, ¬ Interior (d z) → ∀ k, r z k = 0) :
    UniformSmall (magnitude p) ↔ Inside d (magnitude p) := by
  constructor
  · intro small a
    obtain ⟨l,ok⟩ := small.accuracy a
    exact ⟨l,fun z hz _ ↦ ok z hz⟩
  intro test
  apply UniformSmall.iff_accuracy.mpr
  intro a
  obtain ⟨l,ok⟩ := test a
  obtain ⟨u,low⟩ := UniformSmall.accuracy close a
  refine ⟨max l u,fun z hz k hk ↦ ?_⟩
  obtain ⟨late,after⟩ := max_le_iff.mp hz
  by_cases active : Interior (d z)
  · exact ok z late active k hk
  simpa only [magnitude,out z active k,sub_zero] using low z after k hk

def outerPlan (h : Nat → Nat) (d : Target.Selectors m q) : Plans m q (fun _ ↦ 1) :=
  fun z _ ↦ Groups.outer (m z) (h z) (d z).2.2.1

theorem outerPlan_deep (h : Nat → Nat) (d : Target.Selectors m q) : Deep (outerPlan h d) h d :=
  fun _ _ _ _ _ ↦ Groups.outer_deep _ _ _ _

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (T : FlexCase P bits m q) (A : RawCase P bits m q)

noncomputable def flexOuter : Paper.Menu P :=
  flexMenu (outerPlan h T.d) (always h T.d) hh S T.d T.player

noncomputable def rawOuter : Paper.Menu P :=
  rawMenu (outerPlan h A.d) (always h A.d) hh S A.d A.player

noncomputable def outerRoot :=
  rawRoot (outerPlan h A.d) (always h A.d) hh S A.d A.player

variable (room : ∀ z, Nat.clog 2 (q z+2) < h z)
include room

theorem flex_out (z : Nat) (out : ¬ Interior (T.d z)) (k : Nat) :
    flexMiss (outerPlan h T.d) hh S T.d T.player z k = 0 := by
  have lim : ∀ t, Game.QueryBound (flexPlayer T.player 0 z t) (q z+1) := Actor.tagged_limit (fix T.player 0) z
  have zero (b : Bool) :=
    Groups.Covers.no_omission (S := S.S z) (K := S.K z) (e := S.e z)
      (hh := hh z) (f := Derived.transform (S.enc z) (S.decode z)) (k := clipped q z k)
      lim (room z) (Groups.outer_covers lim (room z) (T.before z 0) out) b
  rw [flexMiss,diff,outerPlan,zero,zero,sub_zero]

theorem raw_out (z : Nat) (out : ¬ Interior (A.d z)) (k : Nat) :
    rawMiss (outerPlan h A.d) hh S A.d A.player z k = 0 := by
  have lim : ∀ _ : Slot (q z) → (P z).PK, Game.QueryBound (rawPlayer q A.player 0 z) (q z+1) :=
    fun _ ↦ Actor.originals_limit q (fix A.player 0) z
  have zero (b : Bool) :=
    Groups.Covers.no_omission (S := S.S z) (K := S.K z) (e := S.e z)
      (hh := hh z) (f := Data.unchanged) (k := clipped q z k)
      (A := fun _ ↦ rawPlayer q A.player 0 z) lim (room z)
      (Groups.outer_covers lim (room z) (fun _ ↦ A.before z 0) out) b
  rw [rawMiss,diff,outerPlan,zero,zero,sub_zero]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h) (ok : S.Fast)
include pm pq ph ok

theorem flex_inside_iff (tests : Checks S q (flexOuter hh S T)) :
    UniformSmall (flexKI S hh T.player) ↔ Inside T.d (flexKI S hh T.player) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.flex_eq]
  exact inside_iff (flex_close (G := outerPlan h T.d) (C := always h T.d) pm pq ph room ok (PolyBound.const 1)
    (always_cheap h T.d) (outerPlan_deep h T.d) T.fast T.before tests) (flex_out hh S T room)

theorem raw_inside_iff (tests : Checks S q (rawOuter hh S A))
    (root : RandomBits.Unary.Root S.S S.T q S.e (outerRoot hh S A)) :
    UniformSmall (rawKI S hh A.player q) ↔ Inside A.d (rawKI S hh A.player q) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.raw_eq]
  exact inside_iff (raw_close (G := outerPlan h A.d) (C := always h A.d) pm pq ph room ok (PolyBound.const 1)
    (always_cheap h A.d) (outerPlan_deep h A.d) A.fast A.before tests root) (raw_out hh S A room)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
