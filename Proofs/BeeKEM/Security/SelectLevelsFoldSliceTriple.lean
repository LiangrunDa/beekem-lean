module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSlicePair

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

open Varying (height poly_height)
open Registration

namespace Slice

variable {d : Target.Selectors m q} {p w : PublicEvent m} {u v : Spot.Test m q}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

    (sparse : ActiveSparse S)

include pm pq room sparse

theorem flex_triple (w p : FlexCase P bits m q → PublicEvent m)
    (read : ∀ T, ∃ u, Detects T.d u (w T))
    (near : ∀ T, Residual.Close (totalFlex hh S T.player)
      (fun z k ↦ flexPair hh S T (failed T.d (w T) (p T)) z (clipped q z k))) :
    Target.FlexTest hh S m q ↔ ∀ T : FlexCase P bits m q,
      WindowSmall q (flexEvent hh S T (overdue T.d)) ∧
      WindowSmall q (flexEvent hh S T (conflict T.d (w T))) ∧
      WindowSmall q (flexEvent hh S T (high T.d (w T) (p T))) := by
  have eq := Family.flex_separate_test pm pq room sparse
    (fun T ↦ failed T.d (w T) (p T)) near
  simp only [flex_failed] at eq
  constructor
  · intro secure T
    obtain ⟨u,du⟩ := read T
    have part₁ : WindowSmall q (flexEvent hh S T (conflict T.d (w T))) :=
      flex_necessary pm pq room sparse T secure ((detect_clear pm pq T.d).and du.not)
    have both := eq.mp secure T
    exact ⟨both.1,part₁,part₁.cancel both.2⟩
  intro all
  exact eq.mpr fun T ↦ ⟨(all T).1,(all T).2.1.plus (all T).2.2⟩

theorem raw_triple (w p : RawCase P bits m q → PublicEvent m)
    (read : ∀ A, ∃ u, Detects A.d u (w A))
    (near : ∀ A, Residual.Close (totalRaw m q h hh S A.player)
      (fun z k ↦ rawPair hh S A (failed A.d (w A) (p A)) z (clipped q z k))) :
    Target.RawTest hh S m q ↔ ∀ A : RawCase P bits m q,
      WindowSmall q (rawEvent hh S A (overdue A.d)) ∧
      WindowSmall q (rawEvent hh S A (conflict A.d (w A))) ∧
      WindowSmall q (rawEvent hh S A (high A.d (w A) (p A))) := by
  have eq := Family.raw_separate_test pm pq room sparse
    (fun A ↦ failed A.d (w A) (p A)) near
  simp only [raw_failed] at eq
  constructor
  · intro secure A
    obtain ⟨u,du⟩ := read A
    have part₁ : WindowSmall q (rawEvent hh S A (conflict A.d (w A))) :=
      raw_necessary pm pq room sparse A secure ((detect_clear pm pq A.d).and du.not)
    have both := eq.mp secure A
    exact ⟨both.1,part₁,part₁.cancel both.2⟩
  intro all
  exact eq.mpr fun A ↦ ⟨(all A).1,(all A).2.1.plus (all A).2.2⟩

end Slice

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies
