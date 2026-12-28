module

public import Proofs.BeeKEM.Security.SelectLevelsSummitZero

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

namespace Disclosure

open Agreement
open Pinned (Schedule)

namespace Adaptive

open Distinct (Rank)
open Lottery.Retry (mean)

abbrev Checks (P : Nat → Suite) (bits m q : Nat → Nat) (σ : Nat → Type) :=
  ∀ z, Slot (q z) → Veto.Check (User (m z)) (Response (User (m z)) (P z) (bits z)) (σ z)

def choose (p : Checks P bits m q σ) (c : Rank q) : Screening.Tests P bits m σ :=
  fun z ↦ p z (c z)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable {r : Nat → Nat} (hh : ∀ z, 0 < h z) (S : Setup P bits)

variable (p : Checks P bits m q σ)

noncomputable def flexSide (b : Bool) (T : Tagged P bits m q σ r) : Rows q :=
  fun z k a ↦ mean fun i : Fin (Phase.Private.count r z) ↦
    diff (Derived.rate (hh z) (S.K z) (S.e z) (S.enc z) (S.decode z) (S.S z)
      (fun ids ↦ Summit.part (a.val+1)
        (Actor.select (Veto.tagged (p z a) b (fix T i.val z)) ids)) k)

theorem flex_side (b : Bool) (T : Tagged P bits m q σ r) (c : Rank q) (z k : Nat) :
    totalFlex hh S (tagged c (Screening.tagged (choose p c) b T)) z k =
      flexSide hh S p b T z k (c z) := by
  rw [flex_selected]
  rfl

noncomputable def rawSide (b : Bool) (A : Phase.Private.Original P bits m σ r) : Rows q :=
  fun z k a ↦ mean fun i : Fin (Phase.Private.count r z) ↦
    diff (Plain.rate (q := q z) (hh z) (S.K z) (S.e z) (S.S z)
      (Summit.part (a.val+1) ((Veto.machine (fix A i.val z) (p z a) b).player (q z+1))) k)

theorem raw_side (b : Bool) (A : Phase.Private.Original P bits m σ r) (c : Rank q) (z k : Nat) :
    totalRaw m q h hh S (original c (Screening.original (choose p c) b A)) z k =
      rawSide hh S p b A z k (c z) := by
  rw [raw_selected]
  rfl

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem flex_split (T : Tagged P bits m q σ r) (z k : Nat) (a : Slot (q z)) :
    flexRows hh S T z k a =
      flexSide hh S p true T z k a + flexSide hh S p false T z k a := by
  have : Countable (P z).SK := (S.e z).injective.countable
  have : Countable (P z).DK := (S.key z).injective.countable
  unfold flexRows flexSide
  rw [← Common.Sample.mean_add]
  apply congrArg mean
  funext i
  exact Summit.flex_split (hh z) (S.K z) (S.e z) (S.S z) k (p z a) a
    (S.enc z) (S.decode z) (fix T i.val z)

theorem raw_split (A : Phase.Private.Original P bits m σ r) (z k : Nat) (a : Slot (q z)) :
    rawRows hh S q A z k a =
      rawSide hh S p true A z k a + rawSide hh S p false A z k a := by
  have : Countable (P z).SK := (S.e z).injective.countable
  have : Countable (P z).DK := (S.key z).injective.countable
  unfold rawRows rawSide
  rw [← Common.Sample.mean_add]
  apply congrArg mean
  funext i
  exact Summit.raw_split (hh z) (S.K z) (S.e z) (S.S z) k (p z a) a
    (fix A i.val z)

end Adaptive

end Disclosure

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
