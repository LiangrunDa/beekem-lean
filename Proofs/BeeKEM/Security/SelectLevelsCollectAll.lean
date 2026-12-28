module

public import Proofs.BeeKEM.Security.SelectLevelsCollectMulti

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

namespace Stored

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z)
    (ok : S.Fast) (small : Negligible S.honestError)

include pm pq room ok

section
variable (secure : Paper.Menu.Core S (doubled q) reveal
      (flexWallet (.initial m (doubled q)) (Varying.positive (doubled q)) S))
include secure

theorem flex_case (T : FlexCase P bits m q) :
    UniformSmall (flexKI S hh T.player) ↔ WindowSmall q (fun z k ↦
      totalFlex hh S T.player z k - flexBase hh S (fun a ↦ (T.d a).2.2.1) T.player z k) :=
  flex_iff pm pq room ok (PolyBound.const 0) secure T.fast
    (fun a ↦ (T.d a).2.2.1) (fun z j ids ↦ Narrow.ceiling (T.before z j ids))

theorem flex_test :
    Target.FlexTest hh S m q ↔
      ∀ T : FlexCase P bits m q, WindowSmall q (fun z k ↦
        totalFlex hh S T.player z k - flexBase hh S (fun a ↦ (T.d a).2.2.1) T.player z k) := by
  constructor
  · exact fun all T ↦ (flex_case pm pq room ok secure T).mp (all _ _ T.fast T.before)
  intro each d σ B fast before
  exact (flex_case pm pq room ok secure ⟨σ,d,B,fast,before⟩).mpr (each _)

include ph small in
theorem flex_all :
    FlexAll hh S m q ↔
      ∀ T : FlexCase P bits m q, WindowSmall q (fun z k ↦
        totalFlex hh S T.player z k - flexBase hh S (fun a ↦ (T.d a).2.2.1) T.player z k) :=
  (Target.flex_all pm ok.bits pq ph room small).trans
    (flex_test pm pq room ok secure)

end

section
variable (secure : Paper.Menu.Core S (doubled q) reveal
      (rawWallet (.initial m (doubled q)) (Varying.positive (doubled q)) S))
    (extra : ∀ A, RandomBits.Unary.Root S.S S.T (doubled q) S.e
      (walletRoot (.initial m (doubled q)) (Varying.positive (doubled q)) S A))
include secure extra

theorem raw_case (A : RawCase P bits m q) :
    UniformSmall (rawKI S hh A.player q) ↔ WindowSmall q (fun z k ↦
      totalRaw m q h hh S A.player z k - rawBase hh S (fun a ↦ (A.d a).2.2.1) A.player z k) :=
  raw_iff pm pq room ok (PolyBound.const 0) secure extra A.fast
    (fun a ↦ (A.d a).2.2.1) (fun z j ↦ Narrow.ceiling (A.before z j))

theorem raw_test :
    Target.RawTest hh S m q ↔
      ∀ A : RawCase P bits m q, WindowSmall q (fun z k ↦
        totalRaw m q h hh S A.player z k - rawBase hh S (fun a ↦ (A.d a).2.2.1) A.player z k) := by
  constructor
  · exact fun all A ↦ (raw_case pm pq room ok secure extra A).mp (all _ _ A.fast A.before)
  intro each d σ B fast before
  exact (raw_case pm pq room ok secure extra ⟨σ,d,B,fast,before⟩).mpr (each _)

include ph small in
theorem raw_all :
    RawAll hh S m q ↔
      ∀ A : RawCase P bits m q, WindowSmall q (fun z k ↦
        totalRaw m q h hh S A.player z k - rawBase hh S (fun a ↦ (A.d a).2.2.1) A.player z k) :=
  (Target.raw_all pm ok.bits pq ph room small).trans
    (raw_test pm pq room ok secure extra)

end

end Stored

end Disclosure

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
