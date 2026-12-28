module

public import Proofs.BeeKEM.Security.SelectLevelsLayerRate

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

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (T : FlexCase P bits m q) (A : RawCase P bits m q)

noncomputable def flexTail (r : Nat) : Amount := fun z k ↦
  diff (Wallet.tailRate (hh z) (S.K z) (S.e z) (Derived.transform (S.enc z) (S.decode z))
    k (flexPlayer T.player 0 z) (T.d z).2.2.1 (S.S z) r)

noncomputable def flexLayer (r : Nat) : Amount := fun z k ↦
  diff (Wallet.layerRate (hh z) (S.K z) (S.e z) (Derived.transform (S.enc z) (S.decode z))
    k (flexPlayer T.player 0 z) (T.d z).2.2.1 (S.S z) r)

theorem flex_tail_succ (r : Nat) : flexTail hh S T (r+1) = flexPending r hh S T := by
  funext z k
  exact congrArg diff (Wallet.tailRate_succ _ _ _ _ _ _ _ _ _)

noncomputable def rawTail (r : Nat) : Amount := fun z k ↦
  diff (Wallet.tailRate (hh z) (S.K z) (S.e z) Data.unchanged
    k (fun _ ↦ rawPlayer q A.player 0 z) (A.d z).2.2.1 (S.S z) r)

noncomputable def rawLayer (r : Nat) : Amount := fun z k ↦
  diff (Wallet.layerRate (hh z) (S.K z) (S.e z) Data.unchanged
    k (fun _ ↦ rawPlayer q A.player 0 z) (A.d z).2.2.1 (S.S z) r)

theorem raw_tail_succ (r : Nat) : rawTail hh S A (r+1) = rawPending r hh S A := by
  funext z k
  exact congrArg diff (Wallet.tailRate_succ _ _ _ _ _ _ _ _ _)

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem flex_layer (r z k : Nat) :
    flexLayer hh S T r z k = flexTail hh S T r z k - flexTail hh S T (r+1) z k := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  exact Wallet.layer_diff _ _ _ _ _ _ _ _ _

theorem raw_layer (r z k : Nat) :
    rawLayer hh S A r z k = rawTail hh S A r z k - rawTail hh S A (r+1) z k := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  exact Wallet.layer_diff _ _ _ _ _ _ _ _ _

theorem flex_tail_zero :
    totalFlex hh S T.player = fun z k ↦ flexTail hh S T 0 z (clipped q z k) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  funext z k
  rw [totalFlex,one_tape,Residual.flexTotal,flex_clip hh S T.player z k,
    flexTail,Wallet.tailRate_zero]
  exact Groups.target_score _ _ _ _ _ _ _ _ ⟨T.d z,rfl,T.before z 0⟩
    (Actor.tagged_limit (fix T.player 0) z)

theorem raw_tail_zero :
    totalRaw m q h hh S A.player = fun z k ↦ rawTail hh S A 0 z (clipped q z k) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  funext z k
  rw [totalRaw,one_tape,Residual.rawTotal,raw_clip (q := q) hh S A.player z k,
    rawTail,Wallet.tailRate_zero]
  have eq := Groups.target_score (hh z) (S.K z) (S.e z) Data.unchanged (clipped q z k)
    (fun _ ↦ rawPlayer q A.player 0 z) (A.d z).2.2.1 (S.S z)
    ⟨A.d z,rfl,fun _ ↦ A.before z 0⟩ (fun _ ↦ Actor.originals_limit q (fix A.player 0) z)
  dsimp only [Data.derivedEvent] at eq
  rw [Data.original] at eq
  exact eq

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
