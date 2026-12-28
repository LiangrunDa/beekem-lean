module

public import Proofs.BeeKEM.Security.SelectLevelsPrefixClockGroup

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

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable (hh : ∀ z, 0 < h z) (S : Setup P bits) (T : FlexCase P bits m q) (A : RawCase P bits m q)

def FlexClock : Prop :=
  ∀ z k, 1 ≤ k → k ≤ q z+2 → Groups.Check (hh z) (S.K z) (S.e z)
    (Derived.transform (S.enc z) (S.decode z)) k (flexPlayer T.player 0 z)
    (T.d z).2.2.1 (S.S z) (fun t ↦ PrefixClock.Clear k ((T.d z).2.2.1.val+1) t.log)

def FlexStable : Prop :=
  ∀ z k, 1 ≤ k → k ≤ q z+2 → Groups.Check (hh z) (S.K z) (S.e z)
    (Derived.transform (S.enc z) (S.decode z)) k (flexPlayer T.player 0 z)
    (T.d z).2.2.1 (S.S z) (PrefixClock.Stable (T.d z).2.2.1)

theorem FlexStable.clock (yes : FlexStable hh S T) : FlexClock hh S T :=
  fun z k pos le ↦ Groups.clock_of_stable (yes z k pos le)

theorem FlexReceived.clock (yes : FlexReceived hh S T) : FlexClock hh S T :=
  fun z k pos le ↦ Groups.clock_of_received (yes z k pos le)

def RawClock : Prop :=
  ∀ z k, 1 ≤ k → k ≤ q z+2 → Groups.Check (hh z) (S.K z) (S.e z)
    Data.unchanged k (fun _ ↦ rawPlayer q A.player 0 z)
    (A.d z).2.2.1 (S.S z) (fun t ↦ PrefixClock.Clear k ((A.d z).2.2.1.val+1) t.log)

def RawStable : Prop :=
  ∀ z k, 1 ≤ k → k ≤ q z+2 → Groups.Check (hh z) (S.K z) (S.e z)
    Data.unchanged k (fun _ ↦ rawPlayer q A.player 0 z)
    (A.d z).2.2.1 (S.S z) (PrefixClock.Stable (A.d z).2.2.1)

theorem RawStable.clock (yes : RawStable hh S A) : RawClock hh S A :=
  fun z k pos le ↦ Groups.clock_of_stable (yes z k pos le)

theorem RawReceived.clock (yes : RawReceived hh S A) : RawClock hh S A :=
  fun z k pos le ↦ Groups.clock_of_received (yes z k pos le)

variable {hh S T A}

variable (room : ∀ z, Nat.clog 2 (q z+2) < h z)

include room

theorem FlexClock.covers (done : FlexClock hh S T) :
    FlexRange (prefixPlans h T.d) hh S T.d T.player :=
  fun z k pos le ↦ Groups.prefix_of_clear (Actor.tagged_limit (fix T.player 0) z)
    (room z) (done z k pos le)

theorem RawClock.covers (done : RawClock hh S A) :
    RawRange (prefixPlans h A.d) hh S A.d A.player :=
  fun z k pos le ↦ Groups.prefix_of_clear (fun _ ↦ Actor.originals_limit q (fix A.player 0) z)
    (room z) (done z k pos le)

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h) (ok : S.Fast)
include pm pq ph ok

theorem FlexClock.secure (done : FlexClock hh S T)
    (tests : Checks S q (flexMenu (prefixPlans h T.d) (always h T.d) hh S T.d T.player)) :
    UniformSmall (flexKI S hh T.player) :=
  flex_program pm pq ph room ok (PolyBound.const 1) (always_cheap h T.d) T.fast T.before
    (done.covers room) tests

theorem RawClock.secure (done : RawClock hh S A)
    (tests : Checks S q (rawMenu (prefixPlans h A.d) (always h A.d) hh S A.d A.player))
    (out : RandomBits.Unary.Root S.S S.T q S.e
      (rawRoot (prefixPlans h A.d) (always h A.d) hh S A.d A.player)) :
    UniformSmall (rawKI S hh A.player q) :=
  raw_program pm pq ph room ok (PolyBound.const 1) (always_cheap h A.d) A.fast A.before
    (done.covers room) tests out

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
