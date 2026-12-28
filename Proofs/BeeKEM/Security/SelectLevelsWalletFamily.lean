module

public import Proofs.BeeKEM.Security.SelectLevelsWalletRate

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

structure WalletMenu (m q : Nat → Nat) where
  size : Nat → Nat
  poly : PolyBound size
  menu : ∀ z, Nat → Menu (m z) (q z) (size z)

namespace WalletMenu

open Lottery.Retry.Compile (seekBound seek_poly)
variable (C : WalletMenu m q) (h : Nat → Nat) (d : Target.Selectors m q)

def initial (m q : Nat → Nat) : WalletMenu m q :=
  ⟨fun _ ↦ 1,PolyBound.const 1,fun _ _ ↦ Wallet.prefixMenu _ _⟩

def plans : Plans m q (fun z ↦ C.size z + 1) :=
  fun z k ↦ Wallet.groups (C.menu z k) k (d z).2.2.1 (h z)

def code : Classifiers (C.plans h d) :=
  fun z k ↦ Wallet.classifier (C.menu z k) k (d z).2.2.1 (h z)

theorem cheap (pm : PolyBound m) (pq : PolyBound q) : Cheap (C.code h d) :=
  ⟨_,(seek_poly pm pq C.poly).add (PolyBound.const 4), fun z k _ ↦
    Wallet.within (C.menu z k) k (d z).2.2.1 (h z)⟩

theorem deep : Deep (C.plans h d) h d :=
  fun z k _ _ ↦ Wallet.deep (C.menu z k) k (d z).2.2.1 (h z)

end WalletMenu

def WindowSmall (q : Nat → Nat) (r : Amount) : Prop :=
  ∃ ε, Negligible ε ∧ ∀ z k, 1 ≤ k → k ≤ q z + 2 → ENNReal.ofReal |r z k| ≤ ε z

theorem window_iff (q : Nat → Nat) (r : Amount) :
    UniformSmall (magnitude fun z k ↦ r z (clipped q z k)) ↔ WindowSmall q r := by
  constructor
  · rintro ⟨ε,small,ok⟩
    refine ⟨ε,small,fun z k pos le ↦ ?_⟩
    have eq : clipped q z k = k := min_eq_left le
    simpa only [magnitude,eq] using ok z k pos
  rintro ⟨ε,small,ok⟩
  exact ⟨ε,small,fun z k pos ↦ ok z _ (clipped_pos q z pos) (clipped_le q z k)⟩

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable (C : WalletMenu m q) (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (T : FlexCase P bits m q) (A : RawCase P bits m q)

noncomputable def flexWallet : Paper.Menu P :=
  flexMenu (C.plans h T.d) (C.code h T.d) hh S T.d T.player

noncomputable def rawWallet : Paper.Menu P :=
  rawMenu (C.plans h A.d) (C.code h A.d) hh S A.d A.player

noncomputable def walletRoot :=
  rawRoot (C.plans h A.d) (C.code h A.d) hh S A.d A.player

noncomputable def flexReject : Amount := fun z k ↦
  diff (Wallet.rate (C.menu z k) (hh z) (S.K z) (S.e z)
    (Derived.transform (S.enc z) (S.decode z)) k (flexPlayer T.player 0 z) (T.d z).2.2.1 (S.S z))

noncomputable def rawReject : Amount := fun z k ↦
  diff (Wallet.rate (C.menu z k) (hh z) (S.K z) (S.e z)
    Data.unchanged k (fun _ ↦ rawPlayer q A.player 0 z) (A.d z).2.2.1 (S.S z))

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable (room : ∀ z, Nat.clog 2 (q z+2) < h z)
include room

theorem flexMiss_reject :
    flexMiss (C.plans h T.d) hh S T.d T.player = fun z k ↦ flexReject C hh S T z (clipped q z k) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  funext z k
  exact congrArg diff (Wallet.missed_rate _ _ _ _ _ _ _ _ _
    (Actor.tagged_limit (fix T.player 0) z) (room z) ⟨T.d z,rfl,T.before z 0⟩)

theorem rawMiss_reject :
    rawMiss (C.plans h A.d) hh S A.d A.player = fun z k ↦ rawReject C hh S A z (clipped q z k) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  funext z k
  exact congrArg diff (Wallet.missed_rate _ _ _ _ _ _ _ _ _
    (fun _ ↦ Actor.originals_limit q (fix A.player 0) z) (room z) ⟨A.d z,rfl,fun _ ↦ A.before z 0⟩)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
