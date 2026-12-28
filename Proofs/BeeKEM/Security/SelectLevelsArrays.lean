module

public import Proofs.BeeKEM.Security.SelectLevelsOverflow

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
open Oracle.RandomBits (Program Programs clipped clipped_le clipped_pos)
open Wide.Select.Meter (Classifier)
open Phase.Learning.Meter (Generator)

theorem WindowSmall.iff_of_error {p r err : Amount} (small : WindowSmall q err)
    (le : ∀ z k, 1 ≤ k → k ≤ q z + 2 → |p z k - r z k| ≤ err z k) :
    WindowSmall q p ↔ WindowSmall q r := by
  rw [← window_iff,← window_iff]
  apply Residual.Close.iff_small
  apply ((window_iff q _).mpr small).mono
  intro z k pos
  exact ENNReal.ofReal_le_ofReal ((le z _ (clipped_pos q z pos) (clipped_le q z k)).trans
    (le_abs_self _))

variable {d : Nat → Nat}

def WalletMenu.ofTables (pl : PolyBound L) (F : Cover.Tables m q d L) : WalletMenu m q :=
  ⟨L,pl,F.menus⟩

noncomputable def WalletMenu.array (pm : PolyBound m) (pq : PolyBound q) (pd : Cover.Logarithmic d) :
    WalletMenu m q :=
  .ofTables (Cover.width_poly pm pq pd) (Classical.choice (Cover.exists_tables m q d))

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (T : FlexCase P bits m q) (A : RawCase P bits m q)

noncomputable def flexBlocked : Amount := fun z k ↦
  diff (Wallet.blockedRate (hh z) (S.K z) (S.e z)
    (Derived.transform (S.enc z) (S.decode z)) k (flexPlayer T.player 0 z) (T.d z).2.2.1 (S.S z))

noncomputable def rawBlocked : Amount := fun z k ↦
  diff (Wallet.blockedRate (hh z) (S.K z) (S.e z)
    Data.unchanged k (fun _ ↦ rawPlayer q A.player 0 z) (A.d z).2.2.1 (S.S z))

noncomputable def flexOverflow (d : Nat → Nat) : Amount := fun z k ↦
  let v := Wallet.overflow (hh z) (S.K z) (S.e z)
    (Derived.transform (S.enc z) (S.decode z)) k (flexPlayer T.player 0 z) (T.d z).2.2.1 (S.S z) (d z)
  max (v true) (v false)

noncomputable def rawOverflow (d : Nat → Nat) : Amount := fun z k ↦
  let v := Wallet.overflow (hh z) (S.K z) (S.e z)
    Data.unchanged k (fun _ ↦ rawPlayer q A.player 0 z) (A.d z).2.2.1 (S.S z) (d z)
  max (v true) (v false)

variable (pl : PolyBound L)

theorem flex_saturated (F : Cover.Tables m q (Cover.need q) L) :
    flexReject (.ofTables pl F) hh S T = flexBlocked hh S T := by
  funext z k
  exact congrArg diff (Wallet.saturated _ _ _ _ _ _ _ _ (F.pos z) (F.cover z)
    (Actor.tagged_limit (fix T.player 0) z))

theorem raw_saturated (F : Cover.Tables m q (Cover.need q) L) :
    rawReject (.ofTables pl F) hh S A = rawBlocked hh S A := by
  funext z k
  exact congrArg diff (Wallet.saturated _ _ _ _ _ _ _ _ (F.pos z) (F.cover z)
    (fun _ ↦ Actor.originals_limit q (fix A.player 0) z))

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable (F : Cover.Tables m q d L)

theorem flex_overflow_iff (rare : WindowSmall q (flexOverflow hh S T d)) :
    WindowSmall q (flexReject (.ofTables pl F) hh S T) ↔ WindowSmall q (flexBlocked hh S T) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  exact rare.iff_of_error fun z _ _ _ ↦
    Wallet.diff_le_overflow _ _ _ _ _ _ _ _ (F.pos z) (F.cover z)

theorem raw_overflow_iff (rare : WindowSmall q (rawOverflow hh S A d)) :
    WindowSmall q (rawReject (.ofTables pl F) hh S A) ↔ WindowSmall q (rawBlocked hh S A) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  exact rare.iff_of_error fun z _ _ _ ↦
    Wallet.diff_le_overflow _ _ _ _ _ _ _ _ (F.pos z) (F.cover z)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
