module

public import Proofs.BeeKEM.Security.SelectLevelsAlone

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

def rowPlan (h : Nat → Nat) (d : Target.Selectors m q) : Plans m q (fun _ ↦ 1) :=
  fun z _ ↦ Groups.singleRow (m z) (h z) (d z).2.2.1

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (T : FlexCase P bits m q) (A : RawCase P bits m q)

def FlexIsolated : Prop :=
  ∀ z k, 1 ≤ k → k ≤ q z+2 → Groups.Isolated (hh z) (S.K z) (S.e z)
    (Derived.transform (S.enc z) (S.decode z)) k (flexPlayer T.player 0 z)
    (T.d z).2.2.1 (S.S z)

def RawIsolated : Prop :=
  ∀ z k, 1 ≤ k → k ≤ q z+2 → Groups.Isolated (hh z) (S.K z) (S.e z)
    Data.unchanged k (fun _ ↦ rawPlayer q A.player 0 z) (A.d z).2.2.1 (S.S z)

noncomputable def flexRow : Paper.Menu P :=
  flexMenu (rowPlan h T.d) (always h T.d) hh S T.d T.player

noncomputable def rawRow : Paper.Menu P :=
  rawMenu (rowPlan h A.d) (always h A.d) hh S A.d A.player

noncomputable def rowRoot :=
  rawRoot (rowPlan h A.d) (always h A.d) hh S A.d A.player

variable {hh S T A}
variable (room : ∀ z, Nat.clog 2 (q z+2) < h z)

include room

theorem FlexIsolated.covers (done : FlexIsolated hh S T) :
    FlexRange (rowPlan h T.d) hh S T.d T.player :=
  fun z k pos le ↦ Groups.single_of_isolated (Actor.tagged_limit (fix T.player 0) z)
    (room z) (done z k pos le)

theorem RawIsolated.covers (done : RawIsolated hh S A) :
    RawRange (rowPlan h A.d) hh S A.d A.player :=
  fun z k pos le ↦ Groups.single_of_isolated (fun _ ↦ Actor.originals_limit q (fix A.player 0) z)
    (room z) (done z k pos le)

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h) (ok : S.Fast)
    (small : Negligible S.honestError) {reveal : Bool}
include pq ph ok

include pm in
theorem FlexIsolated.secure (done : FlexIsolated hh S T)
    (tests : Checks S q (flexRow hh S T)) : UniformSmall (flexKI S hh T.player) :=
  flex_program (G := rowPlan h T.d) (C := always h T.d) pm pq ph room ok (PolyBound.const 1)
    (always_cheap h T.d) T.fast T.before (done.covers room) tests

include pm in
theorem RawIsolated.secure (done : RawIsolated hh S A)
    (tests : Checks S q (rawRow hh S A))
    (out : RandomBits.Unary.Root S.S S.T q S.e (rowRoot hh S A)) :
    UniformSmall (rawKI S hh A.player q) :=
  raw_program (G := rowPlan h A.d) (C := always h A.d) pm pq ph room ok (PolyBound.const 1)
    (always_cheap h A.d) A.fast A.before (done.covers room) tests out

local notation "oneUser" => (fun _ : Nat ↦ 0)

theorem flex_zero_test (secure : Paper.Menu.Core S q reveal (flexRow (m := oneUser) (q := q) hh S)) :
    Target.FlexTest hh S oneUser q := by
  intro d σ T fast before
  let a : FlexCase P bits oneUser q := ⟨σ,d,T,fast,before⟩
  have alone : FlexIsolated hh S a := fun _ _ _ _ ↦ Groups.isolated_zero rfl
  have done := alone.secure room (PolyBound.const 0) pq ph ok (Checks.of_core secure a)
  exact done

theorem raw_zero_test (secure : Paper.Menu.Core S q reveal (rawRow (m := oneUser) (q := q) hh S))
    (extra : ∀ A : RawCase P bits oneUser q, RandomBits.Unary.Root S.S S.T q S.e (rowRoot hh S A)) :
    Target.RawTest hh S oneUser q := by
  intro d σ A fast before
  let a : RawCase P bits oneUser q := ⟨σ,d,A,fast,before⟩
  have alone : RawIsolated hh S a := fun _ _ _ _ ↦ Groups.isolated_zero rfl
  have done := alone.secure room (PolyBound.const 0) pq ph ok (Checks.of_core secure a) (extra a)
  exact done

include small

theorem flex_zero (secure : Paper.Menu.Core S q reveal (flexRow (m := oneUser) (q := q) hh S)) :
    FlexAll hh S oneUser q :=
  (Target.flex_all (PolyBound.const 0) ok.bits pq ph (fun z ↦ (room z).le) small).mpr
    (flex_zero_test room pq ph ok secure)

theorem raw_zero (secure : Paper.Menu.Core S q reveal (rawRow (m := oneUser) (q := q) hh S))
    (extra : ∀ A : RawCase P bits oneUser q, RandomBits.Unary.Root S.S S.T q S.e (rowRoot hh S A)) :
    RawAll hh S oneUser q :=
  (Target.raw_all (PolyBound.const 0) ok.bits pq ph (fun z ↦ (room z).le) small).mpr
    (raw_zero_test room pq ph ok secure extra)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
