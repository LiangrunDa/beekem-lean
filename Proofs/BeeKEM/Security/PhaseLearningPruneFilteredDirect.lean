module

public import Proofs.BeeKEM.Security.PhaseLearningPruneFilteredBallot

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select Wide.Select.Common Wide.Select.Common.Route
open Wide.Select.Common.Route.Adaptive Wide.Select.Common.Route.Adaptive.Prefix
open Wide.Select.Common.Route.Adaptive.Prefix.Auto
open Wide.Select.Lottery.Retry (mean)
open Phase.Auto (Cuts)

variable {P : Nat → Suite} {bits : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable {m q h N w p t B W : Nat → Nat} {hh : ∀ z, 0 < h z}
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit}

open ByKey (Audit)
open Residual (Amount magnitude)
open Lottery.AddressSampler (finite)

open HeldOut (Exact)

open Wide.Select.Lottery.Retry (mean_const)

variable (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z))
    (e : ∀ z, (P z).SK ↪ Bits (bits z)) (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q) (X : Drawers P m q h w)

def direct (z k : Nat) : Bool → Fin (widthOf bits q w z) → Bool :=
  ballot k (generate (m z) (q z) (h z) (hh z) (K z) (e z)) (f z) (A z) (X z)

variable {hh K e S f A X}
variable (lim : ∀ z u, Game.QueryBound (A z u) (q z+1)) (src : Exact X S)

omit [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins] in
theorem direct_cap (lim : ∀ z u, Game.QueryBound (A z u) (q z+1)) (z k : Nat) :
    direct hh K e f A X z k = direct hh K e f A X z (cap (q z+1) k) :=
  ballot_cap k _ _ _ _ (lim z)

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

include lim src

theorem remaining_eq :
    Lottery.remaining hh K e S f A = fun z k ↦ Tally.margin (direct hh K e f A X z k) := by
  funext z k
  exact congrArg diff (funext (rate_eq k _ _ _ (src z) (lim z)))

theorem direct_iff (pw : ∀ z, 0 < w z) :
    UniformSmall (magnitude (Lottery.remaining hh K e S f A)) ↔
      Tally.FiniteBalance q (direct hh K e f A X) := by
  rw [remaining_eq lim src]
  have pos (z : Nat) : 0 < Fintype.card (Fin (widthOf bits q w z)) := by
    rw [Fintype.card_fin]
    exact width_pos bits q pw z
  exact (Tally.balanced_iff _ pos).trans (Tally.finite_iff (direct_cap lim))

theorem paired_iff (pw : ∀ z, 0 < w z) :
    UniformSmall (magnitude (Lottery.remaining hh K e S f A)) ↔
      Tally.Paired q (direct hh K e f A X) :=
  (direct_iff lim src pw).trans Tally.paired_iff.symm

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered
