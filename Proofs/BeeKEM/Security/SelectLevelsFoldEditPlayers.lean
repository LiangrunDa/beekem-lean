module

public import Proofs.BeeKEM.Security.SelectLevelsFoldEditFar

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Folded

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (Program Programs clipped clipped_le clipped_pos)
open Levels.Online
open Phase.Learning.Meter (Generator)

namespace EditMenu

open Levels.RunBook.Repair
open Varying (height poly_height)
open Registration
open Levels.Online.Adaptive.Ordinal (Chart)
open Phase.Learning.BatchFit.Many.Meter (pow_poly)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

variable (B : Family.Policies.Rules m q) (R : Nat)
include pm pq room ok

section
variable (T : FlexCase P bits m q) (secure : WithRegistration S q reveal
    (fun _ : Unit ↦ (lift pm pq B R).flex (Spot.always m q) pm pq S T))
include secure

theorem flex_pair :
    UniformSmall (flexKI S hh T.player) ↔ WindowSmall q (flexPair hh S T (far B R T.d)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  obtain ⟨sparse,tests⟩ := Threshold.checked ok.bits secure
  have near := RunMenu.flex_shift (hh := hh) pm pq room ok (lift pm pq B R) sparse T
    (tests ()) (gap_iff pm pq B R T.d)
  rw [Phase.Private.flex_eq,near.iff_small,window_iff]

theorem flex_close (small : SmallOn bits (flexMass hh S T (exceptFor (closeRows B R T.d)))) :
    UniformSmall (flexKI S hh T.player) ↔ WindowSmall q (flexEvent hh S T (overdue T.d)) := by
  have sparse := (Threshold.checked ok.bits secure).1
  exact (flex_pair pm pq room ok B R T secure).trans
    (RunMenu.first_iff (flex_of_on T ((far_sub B R T.d).flex_on pm pq room sparse T small)))

end

section
variable (A : RawCase P bits m q) (secure : WithRegistration S q reveal
    (fun _ : Unit ↦ (lift pm pq B R).raw (Spot.always m q) pm pq S A))
    (out : RandomBits.Unary.Root S.S S.T q S.e
      ((lift pm pq B R).root (Spot.always m q) pm pq S A))
include secure out

theorem raw_pair :
    UniformSmall (rawKI S hh A.player q) ↔ WindowSmall q (rawPair hh S A (far B R A.d)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  obtain ⟨sparse,tests⟩ := Threshold.checked ok.bits secure
  have near := RunMenu.raw_shift (hh := hh) pm pq room ok (lift pm pq B R) sparse A
    (tests ()) out (gap_iff pm pq B R A.d)
  rw [Phase.Private.raw_eq,near.iff_small,window_iff]

theorem raw_close (small : SmallOn bits (rawMass hh S A (exceptFor (closeRows B R A.d)))) :
    UniformSmall (rawKI S hh A.player q) ↔ WindowSmall q (rawEvent hh S A (overdue A.d)) := by
  have sparse := (Threshold.checked ok.bits secure).1
  exact (raw_pair pm pq room ok B R A secure out).trans
    (RunMenu.first_iff (raw_of_on A ((far_sub B R A.d).raw_on pm pq room sparse A small)))

end

end EditMenu

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Folded
