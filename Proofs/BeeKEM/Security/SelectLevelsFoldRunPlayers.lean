module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRunCriterion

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

namespace RunMenu

open Levels.RunBook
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

def light (R : Nat) (d : Target.Selectors m q) : PublicEvent m := fun z k t ↦
  let i := (d z).2.2.1
  Screen.Accept k i.val t → Cuts.Full (Varying.positive q z) k i t →
    (counters t).card ≤ R ∨ (LeafChoice.exposed t).card +
      (billed (Varying.positive q z) k i t).card ≤ R

theorem light_sub (R : Nat) (d : Target.Selectors m q) :
    RealSub q (overflow R d) (exceptFor (light R d)) := by
  intro z k pos _ t run yes ok
  exact (ok yes.1 yes.2.1).elim (snapshots R d run yes).not_ge (old_rows R d pos run yes).not_ge

theorem first_iff {x y : Amount} (small : WindowSmall q y) :
    WindowSmall q (fun z k ↦ x z k + y z k) ↔ WindowSmall q x :=
  ⟨fun sum ↦ small.cancel (by simpa only [add_comm] using sum),fun yes ↦ yes.plus small⟩

variable (R : Nat)
include pm pq room ok

section
variable (T : FlexCase P bits m q) (secure : WithRegistration S q reveal
    (fun _ : Unit ↦ (rules pm pq R).flex (Spot.always m q) pm pq S T))
include secure

theorem flex_pair :
    UniformSmall (flexKI S hh T.player) ↔ WindowSmall q (flexPair hh S T (overflow R T.d)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  obtain ⟨sparse,tests⟩ := Threshold.checked ok.bits secure
  have near := flex_shift (hh := hh) pm pq room ok (rules pm pq R) sparse T (tests ())
    (gap_iff pm pq R T.d)
  rw [Phase.Private.flex_eq,near.iff_small,window_iff]

theorem flex_light (small : SmallOn bits (flexMass hh S T (exceptFor (light R T.d)))) :
    UniformSmall (flexKI S hh T.player) ↔ WindowSmall q (flexEvent hh S T (overdue T.d)) := by
  have sparse := (Threshold.checked ok.bits secure).1
  exact (flex_pair pm pq room ok R T secure).trans
    (first_iff (flex_of_on T ((light_sub R T.d).flex_on pm pq room sparse T small)))

end

section
variable (A : RawCase P bits m q) (secure : WithRegistration S q reveal
    (fun _ : Unit ↦ (rules pm pq R).raw (Spot.always m q) pm pq S A))
    (out : RandomBits.Unary.Root S.S S.T q S.e
      ((rules pm pq R).root (Spot.always m q) pm pq S A))
include secure out

theorem raw_pair :
    UniformSmall (rawKI S hh A.player q) ↔ WindowSmall q (rawPair hh S A (overflow R A.d)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  obtain ⟨sparse,tests⟩ := Threshold.checked ok.bits secure
  have near := raw_shift (hh := hh) pm pq room ok (rules pm pq R) sparse A (tests ()) out
    (gap_iff pm pq R A.d)
  rw [Phase.Private.raw_eq,near.iff_small,window_iff]

theorem raw_light (small : SmallOn bits (rawMass hh S A (exceptFor (light R A.d)))) :
    UniformSmall (rawKI S hh A.player q) ↔ WindowSmall q (rawEvent hh S A (overdue A.d)) := by
  have sparse := (Threshold.checked ok.bits secure).1
  exact (raw_pair pm pq room ok R A secure out).trans
    (first_iff (raw_of_on A ((light_sub R A.d).raw_on pm pq room sparse A small)))

end

end RunMenu

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Folded
