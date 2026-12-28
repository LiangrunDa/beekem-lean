module

public import Proofs.BeeKEM.Security.SelectLevelsPaper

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

def prefixPlans (h : Nat → Nat) (d : Target.Selectors m q) : Plans m q (fun _ ↦ 1) :=
  fun z _ ↦ Groups.prefixPlan (m z) (h z) (d z).2.2.1

def always (h : Nat → Nat) (d : Target.Selectors m q) : Classifiers (prefixPlans h d) :=
  fun _ _ ↦ ⟨fun _ _ ↦ ⟨0,1⟩, fun _ _ ↦ rfl⟩

theorem always_cheap (h : Nat → Nat) (d : Target.Selectors m q) : Cheap (always h d) :=
  ⟨_,PolyBound.const 1,fun _ _ _ _ _ _ _ ↦ le_rfl⟩

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable (hh : ∀ z, 0 < h z) (S : Setup P bits) (T : FlexCase P bits m q) (A : RawCase P bits m q)

def FlexReceived : Prop :=
  ∀ z k, 1 ≤ k → k ≤ q z+2 → Groups.Check (hh z) (S.K z) (S.e z)
    (Derived.transform (S.enc z) (S.decode z)) k (flexPlayer T.player 0 z)
    (T.d z).2.2.1 (S.S z) (Received (T.d z).2.2.1)

def RawReceived : Prop :=
  ∀ z k, 1 ≤ k → k ≤ q z+2 → Groups.Check (hh z) (S.K z) (S.e z)
    Data.unchanged k (fun _ ↦ rawPlayer q A.player 0 z) (A.d z).2.2.1
    (S.S z) (Received (A.d z).2.2.1)

variable {hh S T A}

theorem FlexReceived.never (none : ∀ z tags, NeverCompromise (flexPlayer T.player 0 z tags)) :
    FlexReceived hh S T := by
  intro z k _ _
  refine ae_of_all _ fun x y _ u s leak ↦ ?_
  exact (Common.no_snapshot (((generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z)).derived
    (Derived.transform (S.enc z) (S.decode z))).game) (none z (Derived.tags x))
      k (fun _ ↦ false) (x,y) u s leak).elim

theorem RawReceived.never (none : ∀ z, NeverCompromise (rawPlayer q A.player 0 z)) :
    RawReceived hh S A := by
  intro z k _ _
  refine ae_of_all _ fun x y _ u s leak ↦ ?_
  exact (Common.no_snapshot (((generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z)).derived Data.unchanged).game)
    (none z) k (fun _ ↦ false) (x,y) u s leak).elim

variable (room : ∀ z, Nat.clog 2 (q z+2) < h z)

include room

theorem FlexReceived.covers (done : FlexReceived hh S T) :
    FlexRange (prefixPlans h T.d) hh S T.d T.player :=
  fun z k pos le ↦ Groups.prefix_of_received (Actor.tagged_limit (fix T.player 0) z)
    (room z) (done z k pos le)

theorem RawReceived.covers (done : RawReceived hh S A) :
    RawRange (prefixPlans h A.d) hh S A.d A.player :=
  fun z k pos le ↦ Groups.prefix_of_received (fun _ ↦ Actor.originals_limit q (fix A.player 0) z)
    (room z) (done z k pos le)

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h) (ok : S.Fast)
include pm pq ph ok

theorem FlexReceived.secure (done : FlexReceived hh S T)
    (tests : Checks S q (flexMenu (prefixPlans h T.d) (always h T.d) hh S T.d T.player)) :
    UniformSmall (flexKI S hh T.player) :=
  flex_program pm pq ph room ok (PolyBound.const 1) (always_cheap h T.d) T.fast T.before
    (done.covers room) tests

theorem RawReceived.secure (done : RawReceived hh S A)
    (tests : Checks S q (rawMenu (prefixPlans h A.d) (always h A.d) hh S A.d A.player))
    (out : RandomBits.Unary.Root S.S S.T q S.e
      (rawRoot (prefixPlans h A.d) (always h A.d) hh S A.d A.player)) :
    UniformSmall (rawKI S hh A.player q) :=
  raw_program pm pq ph room ok (PolyBound.const 1) (always_cheap h A.d) A.fast A.before
    (done.covers room) tests out

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
