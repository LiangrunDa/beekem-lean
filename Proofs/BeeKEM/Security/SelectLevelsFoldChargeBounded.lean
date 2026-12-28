module

public import Proofs.BeeKEM.Security.SelectLevelsFoldChargeTransfer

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

namespace Sampling

open Varying (height poly_height)
open Registration
open Attention (Law mass mass_mono Compares)
open RunBook.Repair (expense)

namespace Escape

open Folded
open RunBook (price history)
open RunBook.Repair (wrong)
open LeafChoice (exposed)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

open Reach (flexBook rawBook)
open RosterCases (four)

variable (ph : PolyBound h) (err : Negligible S.honestError) {c : Nat}
    (cap : ∀ z, m z ≤ c)

include cap in
theorem count_le (z : Nat) (t : Transcript (User (m z))) : (exposed t).card ≤ c+1 := by
  refine (Finset.card_le_univ _).trans ?_
  simpa only [User,Fintype.card_fin] using Nat.succ_le_succ (cap z)

include pm pq room ok ph err cap

section
variable (secure : WithRegistration S q reveal (fun x : FlexCase P bits m q × Nat ↦
    (flexBook hh S pq x.1 x.2).flex (Spot.always m q) pm pq S x.1))
include secure

theorem flex_bounded :
    FlexAll hh S m q ↔ ∀ T : FlexCase P bits m q, four T.d (flexScore hh S T) ∧
      Narrow T.d (flexKI S hh T.player) := by
  have sparse := (Threshold.checked ok.bits secure).1
  have all := Target.flex_all (hh := hh) pm ok.bits pq ph room err
  constructor
  · intro yes T
    have pass := all.mp yes
    exact ⟨RosterCases.flex_four pm pq room sparse T pass,
      narrow_of_small _ (pass T.d T.player T.fast T.before)⟩
  intro each
  obtain ⟨p,hard,close,_⟩ := flex_separated pm pq room ok ph err
    (fun _ _ ↦ RunMenu.rules pm pq 0) (fun _ _ ↦ sample pq (RunMenu.rules pm pq 0))
    secure
  apply all.mpr
  intro d σ X fast before
  let T : FlexCase P bits m q := ⟨σ,d,X,fast,before⟩
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have low := (each T).2
  rw [Phase.Private.flex_eq] at low ⊢
  exact transfer (hard T) (fun z _ t _ ↦ count_le cap z t) _
    (flex_additive hh S T) (close T)
    (RosterCases.flex_overdue pm pq room sparse T (each T).1) low

end

section
variable (secure : WithRegistration S q reveal (fun x : RawCase P bits m q × Nat ↦
    (rawBook hh S pq x.1 x.2).raw (Spot.always m q) pm pq S x.1))
    (out : ∀ A b, RandomBits.Unary.Root S.S S.T q S.e
      ((rawBook hh S pq A b).root (Spot.always m q) pm pq S A))
include secure out

theorem raw_bounded :
    RawAll hh S m q ↔ ∀ A : RawCase P bits m q, four A.d (rawScore hh S A) ∧
      Narrow A.d (rawKI S hh A.player q) := by
  have sparse := (Threshold.checked ok.bits secure).1
  have all := Target.raw_all (hh := hh) pm ok.bits pq ph room err
  constructor
  · intro yes A
    have pass := all.mp yes
    exact ⟨RosterCases.raw_four pm pq room sparse A pass,
      narrow_of_small _ (pass A.d A.player A.fast A.before)⟩
  intro each
  obtain ⟨p,hard,close,_⟩ := raw_separated pm pq room ok ph err
    (fun _ _ ↦ RunMenu.rules pm pq 0) (fun _ _ ↦ sample pq (RunMenu.rules pm pq 0))
    secure out
  apply all.mpr
  intro d σ X fast before
  let A : RawCase P bits m q := ⟨σ,d,X,fast,before⟩
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have low := (each A).2
  rw [Phase.Private.raw_eq] at low ⊢
  exact transfer (hard A) (fun z _ t _ ↦ count_le cap z t) _
    (raw_additive hh S A) (close A)
    (RosterCases.raw_overdue pm pq room sparse A (each A).1) low

end

end Escape

end Sampling

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies
