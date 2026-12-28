module

public import Proofs.BeeKEM.Security.SelectLevelsRecentRate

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

def memberGap (R : Nat → Nat) (d : Target.Selectors m q) : PublicEvent m :=
  fun z k ↦ TracePlan.Gap (Varying.positive q z) k (R z) (d z).2.2.1

def cold (d : Target.Selectors m q) : PublicEvent m :=
  fun z k ↦ TracePlan.Cold k (d z).2.2.1

def irregular (R : Nat → Nat) (d : Target.Selectors m q) : PublicEvent m :=
  fun z k ↦ TracePlan.Irregular k (R z) (d z).2.2.1

def covered (R : Nat → Nat) (d : Target.Selectors m q) : PublicEvent m :=
  fun z k ↦ TracePlan.Covered k (R z) (d z).2.2.1

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable {R : Nat → Nat} (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (T : FlexCase P bits m q) (A : RawCase P bits m q)

def flexSupports (p : PublicEvent m) : Prop :=
  ∀ z k, 1 ≤ k → k ≤ q z+2 →
    TracePlan.Supports (q := q z) (hh z) (S.K z) (S.e z)
      (Derived.transform (S.enc z) (S.decode z)) k (flexPlayer T.player 0 z) (p z k)

noncomputable def flexIrregular (R : Nat → Nat) (z k : Nat) :=
  let j := clipped q z k
  Replay.mass (Groups.originalRate (q := q z) (hh z) (S.K z) (S.e z)
    (Derived.transform (S.enc z) (S.decode z)) j (flexPlayer T.player 0 z) (S.S z)
    (fun _ ↦ irregular R T.d z j))

theorem flex_covered_zero (all : flexSupports hh S T (covered R T.d)) :
    UniformSmall (flexIrregular hh S T R) ∧ WindowSmall q (flexEvent hh S T (cold T.d)) := by
  have zero (z k : Nat) (pos : 1 ≤ k) (le : k ≤ q z+2) :=
    TracePlan.covered_zero (hh z) (S.K z) (S.e z)
      (Derived.transform (S.enc z) (S.decode z)) k (flexPlayer T.player 0 z)
      (T.d z).2.2.1 (S.S z) (R z) pos (all z k pos le)
  refine ⟨⟨_,Negligible.zero,fun z k pos ↦ ?_⟩,⟨_,Negligible.zero,fun z k pos le ↦ ?_⟩⟩
  · exact (zero z _ (clipped_pos q z pos) (clipped_le q z k)).1.le
  have eq : flexEvent hh S T (cold T.d) z k = 0 := (zero z k pos le).2
  simp [eq]

def rawSupports (p : PublicEvent m) : Prop :=
  ∀ z k, 1 ≤ k → k ≤ q z+2 →
    TracePlan.Supports (q := q z) (hh z) (S.K z) (S.e z)
      Data.unchanged k (fun _ ↦ rawPlayer q A.player 0 z) (p z k)

noncomputable def rawIrregular (R : Nat → Nat) (z k : Nat) :=
  let j := clipped q z k
  Replay.mass (Groups.originalRate (q := q z) (hh z) (S.K z) (S.e z)
    Data.unchanged j (fun _ ↦ rawPlayer q A.player 0 z) (S.S z)
    (fun _ ↦ irregular R A.d z j))

theorem raw_covered_zero (all : rawSupports hh S A (covered R A.d)) :
    UniformSmall (rawIrregular hh S A R) ∧ WindowSmall q (rawEvent hh S A (cold A.d)) := by
  have zero (z k : Nat) (pos : 1 ≤ k) (le : k ≤ q z+2) :=
    TracePlan.covered_zero (hh z) (S.K z) (S.e z)
      Data.unchanged k (fun _ ↦ rawPlayer q A.player 0 z)
      (A.d z).2.2.1 (S.S z) (R z) pos (all z k pos le)
  refine ⟨⟨_,Negligible.zero,fun z k pos ↦ ?_⟩,⟨_,Negligible.zero,fun z k pos le ↦ ?_⟩⟩
  · exact (zero z _ (clipped_pos q z pos) (clipped_le q z k)).1.le
  have eq : rawEvent hh S A (cold A.d) z k = 0 := (zero z k pos le).2
  simp [eq]

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
