module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSampleSchedule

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

namespace ByPrefix

open Registration
open Adaptive.Learning (Scheme)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

variable (ph : PolyBound h) (small : Negligible S.honestError)
include room ok ph small

section
variable (C : FlexCase P bits m q → Schedule m q)
    (pass : ∀ T, (Study.flex S T).Meets hh S (C T))
    (secure : WithRegistration S q reveal (fun x : FlexCase P bits m q × Nat ↦
      ((Study.flex S x.1).plan hh S (C x.1) pm pq x.2).flex (Spot.always m q) pm pq S x.1))
include pass secure

theorem flex_schedule : FlexAll hh S m q ↔ ∀ T : FlexCase P bits m q,
    WindowSmall q (flexEvent hh S T (overdue T.d)) :=
  Rules.flex_all_approx pm pq room ok ph small (fun T ↦ (Study.flex S T).plan hh S (C T) pm pq)
    (fun T ↦ (Study.flex S T).plan_approx hh S (C T) pm pq (pass T)) secure

end

section
variable (C : RawCase P bits m q → Schedule m q)
    (pass : ∀ A, (Study.raw A).Meets hh S (C A))
    (secure : WithRegistration S q reveal (fun x : RawCase P bits m q × Nat ↦
      ((Study.raw x.1).plan hh S (C x.1) pm pq x.2).raw (Spot.always m q) pm pq S x.1))
    (out : ∀ A a, RandomBits.Unary.Root S.S S.T q S.e
      (((Study.raw A).plan hh S (C A) pm pq a).root (Spot.always m q) pm pq S A))
include pass secure out

theorem raw_schedule : RawAll hh S m q ↔ ∀ A : RawCase P bits m q,
    WindowSmall q (rawEvent hh S A (overdue A.d)) :=
  Rules.raw_all_approx pm pq room ok ph small (fun A ↦ (Study.raw A).plan hh S (C A) pm pq)
    (fun A ↦ (Study.raw A).plan_approx hh S (C A) pm pq (pass A)) secure out

end

end ByPrefix

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies
