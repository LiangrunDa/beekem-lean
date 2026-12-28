module

public import Proofs.BeeKEM.Security.SelectLevelsFoldMinorityIff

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

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

variable (ph : PolyBound h) (small : Negligible S.honestError)
include pm pq

section
theorem flex_few_iff (T : FlexCase P bits m q) :
    FewConflicts (flexLaw hh S T) T.d ↔ ∃ R, Rules.Approx bits T.d (flexMass hh S T) R :=
  (few_iff_visible (flex_compares hh S T) pm pq).trans (flex_visible pq T)

theorem raw_few_iff (A : RawCase P bits m q) :
    FewConflicts (rawLaw hh S A) A.d ↔ ∃ R, Rules.Approx bits A.d (rawMass hh S A) R :=
  (few_iff_visible (raw_compares hh S A) pm pq).trans (raw_visible pq A)

end

include room ok ph small

theorem flex_few (secure : WithRegistration S q reveal (fun x : FlexCase P bits m q × Nat ↦
    (flexBook hh S pq x.1 x.2).flex (Spot.always m q) pm pq S x.1))
    (few : ∀ T : FlexCase P bits m q, FewConflicts (flexLaw hh S T) T.d) :
    FlexAll hh S m q ↔ ∀ T : FlexCase P bits m q,
      WindowSmall q (flexEvent hh S T (overdue T.d)) :=
  flex_all pm pq room ok ph small secure fun T ↦
    (few_iff_visible (flex_compares hh S T) pm pq).mp (few T)

theorem raw_few (secure : WithRegistration S q reveal (fun x : RawCase P bits m q × Nat ↦
    (rawBook hh S pq x.1 x.2).raw (Spot.always m q) pm pq S x.1))
    (out : ∀ A b, RandomBits.Unary.Root S.S S.T q S.e
      ((rawBook hh S pq A b).root (Spot.always m q) pm pq S A))
    (few : ∀ A : RawCase P bits m q, FewConflicts (rawLaw hh S A) A.d) :
    RawAll hh S m q ↔ ∀ A : RawCase P bits m q,
      WindowSmall q (rawEvent hh S A (overdue A.d)) :=
  raw_all pm pq room ok ph small secure out fun A ↦
    (few_iff_visible (raw_compares hh S A) pm pq).mp (few A)

end Reach

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies
