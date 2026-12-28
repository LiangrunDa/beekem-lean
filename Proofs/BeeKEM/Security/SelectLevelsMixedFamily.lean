module

public import Proofs.BeeKEM.Security.SelectLevelsMixedRate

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

structure MixedBudget where
  bound : Nat → Nat
  pos : ∀ z, 0 < bound z
  poly : PolyBound bound

def combinations (q : Nat → Nat) (z : Nat) := (height q z + 1)^(q z - 1)

def MixedBudget.full (cost : PolyBound (combinations q)) : MixedBudget :=
  ⟨combinations q,fun _ ↦ Nat.pow_pos (Nat.succ_pos _),cost⟩

def denied (d : Target.Selectors m q) (z k : Nat) : Transcript (User (m z)) → Prop :=
  Replay.Mixed.Denied (q z) (height q z) k (d z).2.2.1

namespace MixedBudget

variable (D : MixedBudget) (pm : PolyBound m) (pq : PolyBound q)

noncomputable def menu : ReplayMenu m q where
  rows z := Replay.length (m z) (q z) (height q z) 1 (D.bound z)
  width _ := 1
  cheapRows := Replay.length_poly pm pq (poly_height pq) (PolyBound.const 1) D.poly
  cheapWidth := PolyBound.const 1
  entry z _ i := Replay.Mixed.menu (m z) (Varying.positive q z) (D.pos z) i
  ready z _ i := Replay.Mixed.ready (m z) (Varying.positive q z) (D.pos z) i

theorem separate : (D.menu pm pq).Separate := fun _ _ _ ↦ ⟨(0 : Fin 1),rfl⟩

def over (d : Target.Selectors m q) (z k : Nat) : Transcript (User (m z)) → Prop :=
  Replay.Mixed.Over (q z) (height q z) k (D.bound z) (d z).2.2.1

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable (S : Setup P bits) (T : FlexCase P bits m q) (A : RawCase P bits m q)

noncomputable def flexOver (z k : Nat) :=
  let j := clipped q z k
  Replay.mass (Groups.originalRate (q := q z) (Varying.positive q z) (S.K z) (S.e z)
    (Derived.transform (S.enc z) (S.decode z)) j (flexPlayer T.player 0 z) (S.S z) (fun _ ↦ D.over T.d z j))

theorem flexOver_zero (cost : PolyBound (combinations q)) :
    UniformSmall ((full cost).flexOver S T) := by
  refine ⟨_,Negligible.zero,fun z k _ ↦ ?_⟩
  exact (Replay.Mixed.over_zero (Varying.positive q z) (S.K z) (S.e z)
    (Derived.transform (S.enc z) (S.decode z)) (clipped q z k) (flexPlayer T.player 0 z) (T.d z).2.2.1
    (S.S z) (Actor.tagged_limit (fix T.player 0) z) le_rfl).le

noncomputable def rawOver (z k : Nat) :=
  let j := clipped q z k
  Replay.mass (Groups.originalRate (q := q z) (Varying.positive q z) (S.K z) (S.e z)
    Data.unchanged j (fun _ ↦ rawPlayer q A.player 0 z) (S.S z) (fun _ ↦ D.over A.d z j))

theorem rawOver_zero (cost : PolyBound (combinations q)) :
    UniformSmall ((full cost).rawOver S A) := by
  refine ⟨_,Negligible.zero,fun z k _ ↦ ?_⟩
  exact (Replay.Mixed.over_zero (Varying.positive q z) (S.K z) (S.e z)
    Data.unchanged (clipped q z k) (fun _ ↦ rawPlayer q A.player 0 z) (A.d z).2.2.1
    (S.S z) (fun _ ↦ Actor.originals_limit q (fix A.player 0) z) le_rfl).le

end MixedBudget

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
