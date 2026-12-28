module

public import Proofs.BeeKEM.Security.OracleConcrete
public import Proofs.BeeKEM.Security.RawBound
public import Proofs.BeeKEM.Security.FlexBound

@[expose] public section

namespace Proofs.BeeKEM.Security

open MeasureTheory Batch.Path

namespace Raw

variable {P : Suite} {W : Type} {n h N Q : Nat} (D : Cells P W n h N Q)
    [MeasurableSpace W] [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins] (S : Batch.Path.Sources P W)

noncomputable def oneH : Bool → ℝ :=
  Oracle.OneKey.rateOf (own S n h N) S.pairs S.keys S.coins (nike D) N

noncomputable def oneE : Bool → ℝ :=
  Oracle.Single.rateOf (own S n h N) S.pairs S.keys S.coins (se D) N

variable [Countable W] [MeasurableSingletonClass W]
    [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]

theorem hkr_factor {K : Keys P} (pair : ∀ᵐ a ∂S.pairs, K.sk a.1 = a.2) :
    diff (testH D S) = ((N : Nat) : ℝ) * diff (oneH D S) :=
  Oracle.OneKey.factor (own S n h N) S.pairs S.keys S.coins (nike D) pair (nike_allows D)

theorem cpa_factor : diff (testE D S) = (N : ℝ) * diff (oneE D S) :=
  Oracle.Single.factor (own S n h N) S.pairs S.keys S.coins (se D)
    (allows D Delivery.se (fun _ _ ↦ le_rfl))

theorem hkr_cost {K : Keys P} (pair : ∀ᵐ a ∂S.pairs, K.sk a.1 = a.2) :
    |diff (testH D S)| = ((N : Nat) : ℝ) * |diff (oneH D S)| := by
  rw [hkr_factor D S pair, abs_mul, Nat.abs_cast]

theorem cpa_cost : |diff (testE D S)| = (N : ℝ) * |diff (oneE D S)| := by
  rw [cpa_factor, abs_mul, Nat.abs_cast]

end Raw

namespace Flex

variable {P : Suite} {W : Type} {n h N Q : Nat} (D : Cells P W n h N Q)
    [MeasurableSpace W] [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins] (S : Batch.Path.Sources P W)

noncomputable def oneH : Bool → ℝ :=
  Oracle.OneKey.rateOf (own S n h N) S.pairs S.keys S.coins (nike D) (N+1)

noncomputable def oneE : Bool → ℝ :=
  Oracle.Single.rateOf (own S n h N) S.pairs S.keys S.coins (se D) N

variable [Countable W] [MeasurableSingletonClass W]
    [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]

theorem hkr_factor {K : Keys P} (pair : ∀ᵐ a ∂S.pairs, K.sk a.1 = a.2) :
    diff (testH D S) = ((N+1 : Nat) : ℝ) * diff (oneH D S) :=
  Oracle.OneKey.factor (own S n h N) S.pairs S.keys S.coins (nike D) pair (nike_allows D)

theorem cpa_factor : diff (testE D S) = (N : ℝ) * diff (oneE D S) :=
  Oracle.Single.factor (own S n h N) S.pairs S.keys S.coins (se D)
    (allows D Delivery.se (fun _ _ ↦ le_rfl))

theorem hkr_cost {K : Keys P} (pair : ∀ᵐ a ∂S.pairs, K.sk a.1 = a.2) :
    |diff (testH D S)| = ((N+1 : Nat) : ℝ) * |diff (oneH D S)| := by
  rw [hkr_factor D S pair, abs_mul, Nat.abs_cast]

theorem cpa_cost : |diff (testE D S)| = (N : ℝ) * |diff (oneE D S)| := by
  rw [cpa_factor, abs_mul, Nat.abs_cast]

end Flex

end Proofs.BeeKEM.Security
