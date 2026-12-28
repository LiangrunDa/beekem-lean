module

public import Proofs.BeeKEM.Security.SelectLevelsSharedSamplePrecision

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

namespace Pinned

open EndFilter (Test wrap scored)
open Attention (Law eligible serves remaining sweep missed Single)
open FinalTests (event overdueTest missedTest)

variable {d : Target.Selectors m q} {u v : Spot.Test m q} {w : Nat → Nat} {z k a b : Nat}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {p : PublicEvent m}

open Registration

variable (pm : PolyBound m) (pq : PolyBound q)
variable (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (sparse : ActiveSparse S)

def FlexRelative (hh : ∀ z, 0 < h z) (S : Setup P bits) :=
  ∀ (d : Target.Selectors m q) (s : Schedule q) (a : Nat), ∃ b : Nat, ∀ T : FlexCase P bits m q,
    T.d = d → FlexOnly s (eligibleTest pm pq d) T →
    RelativeAt s d (flexLaw hh S T) a b → Precise s a (flexKI S hh T.player)

include room sparse in
theorem flex_of_relative (good : FlexRelative pm pq hh S) : FlexThin pm pq hh S := by
  intro d s a
  obtain ⟨b,all⟩ := good d s (a+1)
  refine ⟨a+1+b+2,fun T eq stay low ↦ ?_⟩
  subst d
  let W := flexLaw hh S T
  let u := eligibleTest pm pq T.d
  let F := screen s T.d W (a+1) u
  let X := selectFlex pq s F T
  have only : FlexOnly s u X := flex_only pq s T fun z t yes ↦
    ((screen_iff s T.d W (a+1) u z _ t).mp yes).1
  have read : RealIff q (FinalTests.event u) (Attention.eligible T.d) :=
    FinalTests.eligible_iff pm pq T.d
  have rel : RelativeAt s T.d (flexLaw hh S X) (a+1) b :=
    relative_at s T.d W (a+1) b low (flex_weight pq s hh S T F) read
  exact precise_of_above s a (m := massAt s T.d W)
    (read.flex_active (hh := hh) pm pq room sparse T)
    (fun z ↦ (flex_dominated hh S T z (s.win z)).2 _)
    (flex_fixed s hh S T stay) (flex_screened pq s hh S T stay (a+1))
    (all X rfl only rel)

def RawRelative (hh : ∀ z, 0 < h z) (S : Setup P bits) :=
  ∀ (d : Target.Selectors m q) (s : Schedule q) (a : Nat), ∃ b : Nat, ∀ A : RawCase P bits m q,
    A.d = d → RawOnly s (eligibleTest pm pq d) A →
    RelativeAt s d (rawLaw hh S A) a b → Precise s a (rawKI S hh A.player q)

include room sparse in
theorem raw_of_relative (good : RawRelative pm pq hh S) : RawThin pm pq hh S := by
  intro d s a
  obtain ⟨b,all⟩ := good d s (a+1)
  refine ⟨a+1+b+2,fun A eq stay low ↦ ?_⟩
  subst d
  let W := rawLaw hh S A
  let u := eligibleTest pm pq A.d
  let F := screen s A.d W (a+1) u
  let X := selectRaw pq s F A
  have only : RawOnly s u X := raw_only pq s A fun z t yes ↦
    ((screen_iff s A.d W (a+1) u z _ t).mp yes).1
  have read : RealIff q (FinalTests.event u) (Attention.eligible A.d) :=
    FinalTests.eligible_iff pm pq A.d
  have rel : RelativeAt s A.d (rawLaw hh S X) (a+1) b :=
    relative_at s A.d W (a+1) b low (raw_weight pq s hh S A F) read
  exact precise_of_above s a (m := massAt s A.d W)
    (read.raw_active (hh := hh) pm pq room sparse A)
    (fun z ↦ (raw_dominated hh S A z (s.win z)).2 _)
    (raw_fixed s hh S A stay) (raw_screened pq s hh S A stay (a+1))
    (all X rfl only rel)

end Pinned

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
