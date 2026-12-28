module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRelativeTransfer

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies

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

open Levels.Online.Adaptive (Policy Encoder Reader)

variable {N : Nat → Nat}

namespace Reach

open Registration Concentration
open Attention (Law mass mass_mono Compares)

namespace Relative

open Pinned (Schedule Precise selectFlex selectRaw FlexOnly RawOnly)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

variable (ph : PolyBound h) (small : Negligible S.honestError)

include pm pq room ok

section
variable (secure : WithRegistration S q reveal (fun x : FlexCase P bits m q × Nat ↦
    (flexBook hh S pq x.1 x.2).flex (Spot.always m q) pm pq S x.1))
include secure

theorem flex_test : Target.FlexTest hh S m q ↔
    Pinned.FlexLate pm pq hh S ∧ FlexCheck pm pq hh S := by
  refine ⟨fun yes ↦ ⟨(Pinned.flex_necessary pm pq yes).1,flex_necessary pm pq yes⟩,?_⟩
  obtain ⟨sparse,tests⟩ := Folded.Threshold.checked ok.bits secure
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rintro ⟨late,all⟩ d σ B fast before
  let T : FlexCase P bits m q := ⟨σ,d,B,fast,before⟩
  change UniformSmall (flexKI S hh T.player)
  rw [Phase.Private.flex_eq]
  refine Pinned.approximate ?_ (flex_precise pm pq room sparse all T)
  intro j
  exact Pinned.drop (Pinned.flex_late pm pq room sparse late T)
    ((flexBook hh S pq T j).flex_gap pm pq room ok sparse T (tests (T,j)))

include ph small in
theorem flex_all : FlexAll hh S m q ↔ Pinned.FlexLate pm pq hh S ∧ FlexCheck pm pq hh S :=
  (Target.flex_all pm ok.bits pq ph room small).trans (flex_test pm pq room ok secure)

end

section
variable (secure : WithRegistration S q reveal (fun x : RawCase P bits m q × Nat ↦
    (rawBook hh S pq x.1 x.2).raw (Spot.always m q) pm pq S x.1))
    (out : ∀ A b, RandomBits.Unary.Root S.S S.T q S.e
      ((rawBook hh S pq A b).root (Spot.always m q) pm pq S A))
include secure out

theorem raw_test : Target.RawTest hh S m q ↔
    Pinned.RawLate pm pq hh S ∧ RawCheck pm pq hh S := by
  refine ⟨fun yes ↦ ⟨(Pinned.raw_necessary pm pq yes).1,raw_necessary pm pq yes⟩,?_⟩
  obtain ⟨sparse,tests⟩ := Folded.Threshold.checked ok.bits secure
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rintro ⟨late,all⟩ d σ B fast before
  let A : RawCase P bits m q := ⟨σ,d,B,fast,before⟩
  change UniformSmall (rawKI S hh A.player q)
  rw [Phase.Private.raw_eq]
  refine Pinned.approximate ?_ (raw_precise pm pq room sparse all A)
  intro j
  exact Pinned.drop (Pinned.raw_late pm pq room sparse late A)
    ((rawBook hh S pq A j).raw_gap pm pq room ok sparse A (tests (A,j)) (out A j))

include ph small in
theorem raw_all : RawAll hh S m q ↔ Pinned.RawLate pm pq hh S ∧ RawCheck pm pq hh S :=
  (Target.raw_all pm ok.bits pq ph room small).trans (raw_test pm pq room ok secure out)

end

end Relative

end Reach

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies
