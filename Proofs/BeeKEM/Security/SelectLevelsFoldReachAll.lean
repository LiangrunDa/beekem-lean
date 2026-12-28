module

public import Proofs.BeeKEM.Security.SelectLevelsFoldReachGames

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

theorem isolated_small {d : Target.Selectors m q} {p : PublicEvent m}
    {cost : PublicEvent m → Nat → Nat → ℝ≥0∞}
    (vis : Visible bits d cost) (iso : Isolated bits d cost p) : SmallOn bits (cost p) := by
  by_contra no
  obtain ⟨c,hi⟩ := vis p iso.1 no
  rw [c.eq_covered] at hi
  exact hi (iso.2 c.menu)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

variable (ph : PolyBound h) (small : Negligible S.honestError)
include pm pq room ok ph small

section
variable (secure : WithRegistration S q reveal (fun x : FlexCase P bits m q × Nat ↦
    (flexBook hh S pq x.1 x.2).flex (Spot.always m q) pm pq S x.1))
include secure

theorem flex_separated :
    ∃ p : FlexCase P bits m q → PublicEvent m,
      (∀ T, Isolated bits T.d (flexMass hh S T) (p T)) ∧
      (∀ T, Residual.Close (totalFlex hh S T.player)
        (fun z k ↦ flexPair hh S T (p T) z (clipped q z k))) ∧
      (FlexAll hh S m q ↔ ∀ T,
        WindowSmall q (flexEvent hh S T (overdue T.d)) ∧
        WindowSmall q (flexEvent hh S T (p T))) := by
  obtain ⟨sparse,tests⟩ := Folded.Threshold.checked ok.bits secure
  choose p iso close using fun T : FlexCase P bits m q ↦
    flex_decompose pm pq room ok sparse T (fun b ↦ tests (T,b))
  exact ⟨p,iso,close,flex_separate pm pq ph room ok small sparse p close⟩

theorem flex_all (vis : ∀ T : FlexCase P bits m q, Visible bits T.d (flexMass hh S T)) :
    FlexAll hh S m q ↔ ∀ T : FlexCase P bits m q,
      WindowSmall q (flexEvent hh S T (overdue T.d)) := by
  obtain ⟨p,iso,_,sep⟩ := flex_separated pm pq room ok ph small secure
  exact sep.trans ⟨fun yes T ↦ (yes T).1,
    fun yes T ↦ ⟨yes T,flex_of_on T (isolated_small (vis T) (iso T))⟩⟩

end

section
variable (secure : WithRegistration S q reveal (fun x : RawCase P bits m q × Nat ↦
    (rawBook hh S pq x.1 x.2).raw (Spot.always m q) pm pq S x.1))
    (out : ∀ A b, RandomBits.Unary.Root S.S S.T q S.e
      ((rawBook hh S pq A b).root (Spot.always m q) pm pq S A))
include secure out

theorem raw_separated :
    ∃ p : RawCase P bits m q → PublicEvent m,
      (∀ A, Isolated bits A.d (rawMass hh S A) (p A)) ∧
      (∀ A, Residual.Close (totalRaw m q h hh S A.player)
        (fun z k ↦ rawPair hh S A (p A) z (clipped q z k))) ∧
      (RawAll hh S m q ↔ ∀ A,
        WindowSmall q (rawEvent hh S A (overdue A.d)) ∧
        WindowSmall q (rawEvent hh S A (p A))) := by
  obtain ⟨sparse,tests⟩ := Folded.Threshold.checked ok.bits secure
  choose p iso close using fun A : RawCase P bits m q ↦
    raw_decompose pm pq room ok sparse A (fun b ↦ tests (A,b)) (out A)
  exact ⟨p,iso,close,raw_separate pm pq ph room ok small sparse p close⟩

theorem raw_all (vis : ∀ A : RawCase P bits m q, Visible bits A.d (rawMass hh S A)) :
    RawAll hh S m q ↔ ∀ A : RawCase P bits m q,
      WindowSmall q (rawEvent hh S A (overdue A.d)) := by
  obtain ⟨p,iso,_,sep⟩ := raw_separated pm pq room ok ph small secure out
  exact sep.trans ⟨fun yes A ↦ (yes A).1,
    fun yes A ↦ ⟨yes A,raw_of_on A (isolated_small (vis A) (iso A))⟩⟩

end

end Reach

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies
