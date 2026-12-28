module

public import Proofs.BeeKEM.Security.OracleConcreteCost

@[expose] public section

namespace Proofs.BeeKEM.Security

open MeasureTheory Batch.Path

namespace Raw

variable {P : Suite} {W : Type} {n h N Q : Nat} (D : Cells P W n h N Q)
    [MeasurableSpace W] [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins] (S : Batch.Path.Sources P W)

noncomputable def oneSum : ℝ :=
  (N : ℝ) * diff (oneH D S) + (N : ℝ) * diff (oneE D S) + diff (testOut D S)

noncomputable def oneBound : ℝ :=
  (N : ℝ) * |diff (oneH D S)| + (N : ℝ) * |diff (oneE D S)| + |diff (testOut D S)|

variable [Countable W] [MeasurableSingletonClass W]
    [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]

theorem oneSum_eq {K : Keys P} (pair : ∀ᵐ a ∂S.pairs, K.sk a.1 = a.2) :
    oneSum D S = diff (testH D S) + diff (testE D S) + diff (testOut D S) := by
  rw [oneSum, hkr_factor D S pair, cpa_factor]

theorem oneBound_eq {K : Keys P} (pair : ∀ᵐ a ∂S.pairs, K.sk a.1 = a.2) :
    oneBound D S = |diff (testH D S)| + |diff (testE D S)| + |diff (testOut D S)| := by
  rw [oneBound, hkr_cost D S pair, cpa_cost]

end Raw

namespace Flex

variable {P : Suite} {W : Type} {n h N Q : Nat} (D : Cells P W n h N Q)
    [MeasurableSpace W] [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins] (S : Batch.Path.Sources P W)

noncomputable def oneSum : ℝ :=
  ((N+1 : Nat) : ℝ) * diff (oneH D S) + (N : ℝ) * diff (oneE D S)

noncomputable def oneBound : ℝ :=
  ((N+1 : Nat) : ℝ) * |diff (oneH D S)| + (N : ℝ) * |diff (oneE D S)|

variable [Countable W] [MeasurableSingletonClass W]
    [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]

theorem oneSum_eq {K : Keys P} (pair : ∀ᵐ a ∂S.pairs, K.sk a.1 = a.2) :
    oneSum D S = diff (testH D S) + diff (testE D S) := by
  rw [oneSum, hkr_factor D S pair, cpa_factor]

theorem oneBound_eq {K : Keys P} (pair : ∀ᵐ a ∂S.pairs, K.sk a.1 = a.2) :
    oneBound D S = |diff (testH D S)| + |diff (testE D S)| := by
  rw [oneBound, hkr_cost D S pair, cpa_cost]

end Flex

end Proofs.BeeKEM.Security
