module

public import Proofs.BeeKEM.Security.SelectLevelsAdjacentQuota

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

def spacing (R : Nat → Nat) (d : Target.Selectors m q) : PublicEvent m :=
  fun z k ↦ Adjacent.Hard (Varying.positive q z) k (R z) (d z).2.2.1

def stableLeaves (R r : Nat → Nat) (d : Target.Selectors m q) : PublicEvent m :=
  fun z k ↦ Adjacent.Stable (Varying.positive q z) k (R z) (r z) (d z).2.2.1

namespace Quota

variable (D : Quota) (pm : PolyBound m) (pq : PolyBound q) (R : Nat → Nat) (d : Target.Selectors m q)

def thin : PublicEvent m :=
  fun z k t ↦
    let i := (d z).2.2.1
    let hh := Varying.positive q z
    Screen.Accept k i.val t → ¬ (Profile.entire (m z) (q z)).OutsideWallet t.log k →
      TracePlan.CheckedOld hh k i t → Adjacent.Thin hh k (R z) (D.bias z) (D.radius z) i t

def undecided : PublicEvent m :=
  fun z k t ↦
    let i := (d z).2.2.1
    let hh := Varying.positive q z
    Screen.Accept k i.val t ∧ ¬ (Profile.entire (m z) (q z)).OutsideWallet t.log k ∧
      TracePlan.CheckedOld hh k i t ∧ (∃ a < height q z, Adjacent.fixed hh k i t a ≤ R z) ∧
      ¬ Adjacent.Enough hh k (R z) (D.bias z) (D.radius z) i t

theorem small_sub : RealSub q (D.undecided R d) (exceptFor (D.thin R d)) := by
  intro z k _ _ t _ bad ok
  have thin' := ok bad.1 bad.2.1 bad.2.2.1
  exact bad.2.2.2.2 (Adjacent.thin_enough thin' (.inr bad.2.2.2.1))

theorem between : BetweenEvents q (spacing R d) ((D.refs pm pq).pending (.full R) d)
    (D.undecided R d) := by
  intro z k _ _ t run
  refine ⟨Adjacent.hard_pending run,fun lost ↦ ?_⟩
  apply or_iff_not_imp_left.mpr
  intro no
  have check : TracePlan.CheckedOld (Varying.positive q z) k (d z).2.2.1 t := by
    by_contra deny
    exact no ⟨lost.1,lost.2.2,Or.inl deny⟩
  have top := (run.checked lost.1).mpr check
  refine ⟨lost.1,lost.2.2,check,(Adjacent.fixed_iff _ top).mpr
    (fun g ↦ no ⟨lost.1,lost.2.2,Or.inr g⟩),?_⟩
  exact fun paid ↦ lost.2.1 (Adjacent.pay run (D.covers m q z) top paid)

theorem stable_sub {r : Nat → Nat} (pr : Cover.Logarithmic r) :
    RealSub q (((balanced pr).refs pm pq).pending (.full R) d) (exceptFor (stableLeaves R r d)) :=
  fun z _ pos _ _ run lost ok ↦ Adjacent.no_pending run pos ((balanced pr).covers m q z) ok lost

end Quota

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
