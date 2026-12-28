module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRouteRest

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

namespace RouteMenu

open Levels.Assignment
open Levels.RunBook.Repair (expense)
open Varying (height poly_height)
open Registration
open Phase.Learning.BatchFit.Many.Meter (pow_poly)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

variable (pl : PolyBound L) (B : Family.Policies.Rules m q)
    (D : Prior B) (R : Nat) {p : PublicEvent m}

include pm pq room ok pl

section
variable (T : FlexCase P bits m q) (secure : WithRegistration S q reveal
    (fun _ : Unit ↦ (rules pm pq pl B D R).flex (Spot.always m q) pm pq S T))
include secure

theorem flex_pair :
    UniformSmall (flexKI S hh T.player) ↔
      WindowSmall q (flexPair hh S T (rest B D R T.d L)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  obtain ⟨sparse,tests⟩ := Threshold.checked ok.bits secure
  have eq := RunMenu.flex_shift (hh := hh) pm pq room ok (rules pm pq pl B D R) sparse T
    (tests ()) (gap_iff pm pq pl B D R T.d)
  rw [Phase.Private.flex_eq,eq.iff_small,window_iff]

theorem flex_late (sub : RealSub q (rest B D R T.d L) (exceptFor p))
    (small : SmallOn bits (flexMass hh S T (exceptFor p))) :
    UniformSmall (flexKI S hh T.player) ↔ WindowSmall q (flexEvent hh S T (overdue T.d)) := by
  have sparse := (Threshold.checked ok.bits secure).1
  exact (flex_pair pm pq room ok pl B D R T secure).trans
    (RunMenu.first_iff (flex_of_on T (sub.flex_on pm pq room sparse T small)))

end

section
variable (A : RawCase P bits m q) (secure : WithRegistration S q reveal
    (fun _ : Unit ↦ (rules pm pq pl B D R).raw (Spot.always m q) pm pq S A))
    (out : RandomBits.Unary.Root S.S S.T q S.e
      ((rules pm pq pl B D R).root (Spot.always m q) pm pq S A))
include secure out

theorem raw_pair :
    UniformSmall (rawKI S hh A.player q) ↔
      WindowSmall q (rawPair hh S A (rest B D R A.d L)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  obtain ⟨sparse,tests⟩ := Threshold.checked ok.bits secure
  have eq := RunMenu.raw_shift (hh := hh) pm pq room ok (rules pm pq pl B D R) sparse A
    (tests ()) out (gap_iff pm pq pl B D R A.d)
  rw [Phase.Private.raw_eq,eq.iff_small,window_iff]

theorem raw_late (sub : RealSub q (rest B D R A.d L) (exceptFor p))
    (small : SmallOn bits (rawMass hh S A (exceptFor p))) :
    UniformSmall (rawKI S hh A.player q) ↔ WindowSmall q (rawEvent hh S A (overdue A.d)) := by
  have sparse := (Threshold.checked ok.bits secure).1
  exact (raw_pair pm pq room ok pl B D R A secure out).trans
    (RunMenu.first_iff (raw_of_on A (sub.raw_on pm pq room sparse A small)))

end

end RouteMenu

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Folded
