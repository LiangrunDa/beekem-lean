module

public import Proofs.BeeKEM.Security.SelectLevelsArrays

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

theorem query_poly (few : Cover.Logarithmic (Cover.need q)) : PolyBound q := by
  obtain ⟨b,l,le⟩ := Cover.log_iff.mp few
  refine ⟨b,l,fun z hz ↦ le_trans ?_ (le z hz)⟩
  have strict : q z - 1 < 2^(q z - 1) := Nat.lt_two_pow_self
  change q z ≤ 2^(q z - 1)
  omega

noncomputable def WalletMenu.logMenu (pm : PolyBound m) (few : Cover.Logarithmic (Cover.need q)) :
    WalletMenu m q :=
  .array pm (query_poly few) few

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (room : ∀ z, Nat.clog 2 (q z+2) < h z) (ok : S.Fast)
    (small : Negligible S.honestError)

include pm ph room ok small

section
variable (few : Cover.Logarithmic (Cover.need q))

theorem flex_logarithmic
    (secure : Paper.Menu.Core S q reveal (flexWallet (.logMenu pm few) hh S)) :
    FlexAll hh S m q ↔ ∀ T : FlexCase P bits m q, WindowSmall q (flexBlocked hh S T) := by
  rw [flex_wallet pm (query_poly few) ph room ok small (fun _ ↦ .logMenu pm few) secure]
  exact forall_congr' fun T ↦ Iff.of_eq <| congrArg (WindowSmall q)
    (flex_saturated hh S T (Cover.width_poly pm (query_poly few) few)
      (Classical.choice (Cover.exists_tables m q (Cover.need q))))

theorem raw_logarithmic
    (secure : Paper.Menu.Core S q reveal (rawWallet (.logMenu pm few) hh S))
    (extra : ∀ A, RandomBits.Unary.Root S.S S.T q S.e (walletRoot (.logMenu pm few) hh S A)) :
    RawAll hh S m q ↔ ∀ A : RawCase P bits m q, WindowSmall q (rawBlocked hh S A) := by
  rw [raw_wallet pm (query_poly few) ph room ok small (fun _ ↦ .logMenu pm few) secure extra]
  exact forall_congr' fun A ↦ Iff.of_eq <| congrArg (WindowSmall q)
    (raw_saturated hh S A (Cover.width_poly pm (query_poly few) few)
      (Classical.choice (Cover.exists_tables m q (Cover.need q))))

end

variable {d : Nat → Nat} (pd : Cover.Logarithmic d)
include pq

theorem flex_overflow
    (secure : Paper.Menu.Core S q reveal (flexWallet (.array pm pq pd) hh S))
    (rare : ∀ T : FlexCase P bits m q, WindowSmall q (flexOverflow hh S T d)) :
    FlexAll hh S m q ↔ ∀ T : FlexCase P bits m q, WindowSmall q (flexBlocked hh S T) := by
  rw [flex_wallet pm pq ph room ok small (fun _ ↦ .array pm pq pd) secure]
  exact forall_congr' fun T ↦ flex_overflow_iff hh S T (Cover.width_poly pm pq pd)
    (Classical.choice (Cover.exists_tables m q d)) (rare T)

theorem raw_overflow
    (secure : Paper.Menu.Core S q reveal (rawWallet (.array pm pq pd) hh S))
    (extra : ∀ A, RandomBits.Unary.Root S.S S.T q S.e (walletRoot (.array pm pq pd) hh S A))
    (rare : ∀ A : RawCase P bits m q, WindowSmall q (rawOverflow hh S A d)) :
    RawAll hh S m q ↔ ∀ A : RawCase P bits m q, WindowSmall q (rawBlocked hh S A) := by
  rw [raw_wallet pm pq ph room ok small (fun _ ↦ .array pm pq pd) secure extra]
  exact forall_congr' fun A ↦ raw_overflow_iff hh S A (Cover.width_poly pm pq pd)
    (Classical.choice (Cover.exists_tables m q d)) (rare A)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
