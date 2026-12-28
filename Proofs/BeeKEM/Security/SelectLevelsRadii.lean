module

public import Proofs.BeeKEM.Security.SelectLevelsLayers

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

variable {S : Setup P bits} {reveal : Bool}

theorem core_product {ι κ : Type*} (F : ι → κ → Paper.Menu P) :
    Paper.Menu.Core S q reveal (fun a : ι × κ ↦ F a.1 a.2) ↔
    ∀ i, Paper.Menu.Core S q reveal (F i) := by
  constructor
  · intro sec i
    exact ⟨fun n r v ⟨j,h⟩ ↦ sec.hk n r v ⟨(i,j),h⟩,
      fun n r v ⟨j,h⟩ ↦ sec.se n r v ⟨(i,j),h⟩⟩
  intro sec
  exact ⟨fun n r v ⟨⟨i,j⟩,h⟩ ↦ (sec i).hk n r v ⟨j,h⟩,
    fun n r v ⟨⟨i,j⟩,h⟩ ↦ (sec i).se n r v ⟨j,h⟩⟩

variable (pm : PolyBound m) (pq : PolyBound q)

noncomputable def flexRadii (S : Setup P bits) (a : Nat × FlexCase P bits m q) :=
  flexWallet (.cuts pm pq a.1) (Varying.positive q) S a.2

noncomputable def rawRadii (S : Setup P bits) (a : Nat × RawCase P bits m q) :=
  rawWallet (.cuts pm pq a.1) (Varying.positive q) S a.2

theorem flex_radii_iff :
    Paper.Menu.Core S q reveal (flexRadii pm pq S) ↔
    ∀ R, Paper.Menu.Core S q reveal (flexWallet (.cuts pm pq R) (Varying.positive q) S) :=
  core_product (fun R ↦ flexWallet (.cuts pm pq R) (Varying.positive q) S)

theorem raw_radii_iff :
    Paper.Menu.Core S q reveal (rawRadii pm pq S) ↔
    ∀ R, Paper.Menu.Core S q reveal (rawWallet (.cuts pm pq R) (Varying.positive q) S) :=
  core_product (fun R ↦ rawWallet (.cuts pm pq R) (Varying.positive q) S)

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} (ph : PolyBound h)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z)
    (ok : S.Fast) (small : Negligible S.honestError) {B : Paper.Wire S} (cheap : B.Fast)
include pm pq ph room ok small cheap

theorem flex_bracket_wire (secure : B.Secure q reveal (flexRadii pm pq S)) :
    FlexAll hh S m q ↔ ∀ T : FlexCase P bits m q, Bracket q (fun R ↦ flexPending R hh S T) :=
  flex_bracket pm pq room ok ph small ((flex_radii_iff pm pq).mp (secure.core ok pq cheap))

theorem raw_bracket_wire (secure : B.Secure q reveal (rawRadii pm pq S))
    (extra : ∀ R A, RandomBits.Unary.Root S.S S.T q S.e
      (walletRoot (.cuts pm pq R) (Varying.positive q) S A)) :
    RawAll hh S m q ↔ ∀ A : RawCase P bits m q, Bracket q (fun R ↦ rawPending R hh S A) :=
  raw_bracket pm pq room ok ph small ((raw_radii_iff pm pq).mp (secure.core ok pq cheap)) extra

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
