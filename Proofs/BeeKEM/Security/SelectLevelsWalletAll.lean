module

public import Proofs.BeeKEM.Security.SelectLevelsWalletFamily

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

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (room : ∀ z, Nat.clog 2 (q z+2) < h z) (ok : S.Fast)
    (small : Negligible S.honestError)
include pm pq ph room ok

theorem flex_wallet_iff (C : WalletMenu m q) (T : FlexCase P bits m q)
    (tests : Checks S q (flexWallet C hh S T)) :
    UniformSmall (flexKI S hh T.player) ↔ WindowSmall q (flexReject C hh S T) := by
  rw [flex_iff pm pq ph room ok (C.poly.add (PolyBound.const 1)) (C.cheap h T.d pm pq)
    (C.deep h T.d) T.fast T.before tests, flexMiss_reject C hh S T room,window_iff]

theorem raw_wallet_iff (C : WalletMenu m q) (A : RawCase P bits m q)
    (tests : Checks S q (rawWallet C hh S A))
    (extra : RandomBits.Unary.Root S.S S.T q S.e (walletRoot C hh S A)) :
    UniformSmall (rawKI S hh A.player q) ↔ WindowSmall q (rawReject C hh S A) := by
  rw [raw_iff pm pq ph room ok (C.poly.add (PolyBound.const 1)) (C.cheap h A.d pm pq)
    (C.deep h A.d) A.fast A.before tests extra, rawMiss_reject C hh S A room,window_iff]

section
variable (pick : FlexCase P bits m q → WalletMenu m q)
    (secure : Paper.Menu.Core S q reveal (fun T ↦ flexWallet (pick T) hh S T))
include secure

theorem flex_wallet_test :
    Target.FlexTest hh S m q ↔ ∀ T, WindowSmall q (flexReject (pick T) hh S T) := by
  have eq (T : FlexCase P bits m q) :=
    flex_wallet_iff pm pq ph room ok (pick T) T (Checks.of_core secure T)
  constructor
  · exact fun all T ↦ (eq T).mp (all T.d T.player T.fast T.before)
  intro all d σ A fast before
  let T : FlexCase P bits m q := ⟨σ,d,A,fast,before⟩
  exact (eq T).mpr (all T)

include small in
theorem flex_wallet :
    FlexAll hh S m q ↔ ∀ T, WindowSmall q (flexReject (pick T) hh S T) :=
  (Target.flex_all pm ok.bits pq ph (fun z ↦ (room z).le) small).trans
    (flex_wallet_test pm pq ph room ok pick secure)

end

section
variable (pick : RawCase P bits m q → WalletMenu m q)
    (secure : Paper.Menu.Core S q reveal (fun A ↦ rawWallet (pick A) hh S A))
    (extra : ∀ A, RandomBits.Unary.Root S.S S.T q S.e (walletRoot (pick A) hh S A))
include secure extra

theorem raw_wallet_test :
    Target.RawTest hh S m q ↔ ∀ A, WindowSmall q (rawReject (pick A) hh S A) := by
  have eq (A : RawCase P bits m q) :=
    raw_wallet_iff pm pq ph room ok (pick A) A (Checks.of_core secure A) (extra A)
  constructor
  · exact fun all A ↦ (eq A).mp (all A.d A.player A.fast A.before)
  intro all d σ B fast before
  let A : RawCase P bits m q := ⟨σ,d,B,fast,before⟩
  exact (eq A).mpr (all A)

include small in
theorem raw_wallet :
    RawAll hh S m q ↔ ∀ A, WindowSmall q (rawReject (pick A) hh S A) :=
  (Target.raw_all pm ok.bits pq ph (fun z ↦ (room z).le) small).trans
    (raw_wallet_test pm pq ph room ok pick secure extra)

end

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
