module

public import Proofs.BeeKEM.Security.PhaseLearningPruneTallyFamily
public import Proofs.BeeKEM.Security.PhaseLearningPruneTallyBalanced

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Tally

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

theorem card_pos (J : Cuts q N) (pw : ∀ z, 0 < w z) (bits t : Nat → Nat) (z : Nat) :
    0 < Fintype.card (Ticket bits q N w t z) := by
  apply Fintype.card_pos_iff.mpr
  exact ⟨⟨0,pow_pos (pw z) _⟩,⟨0,(J z).nonempty _⟩,⟨0,pw z⟩⟩

variable (J : Cuts q N) (hh : ∀ z, 0 < h z)
    (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z)) (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q) (C : Plans bits m q N B W)
    (X : Drawers P m q h w)
    (pw : ∀ z, 0 < w z) (t : Nat → Nat)

variable {J hh K e S f A X}
variable (lim : ∀ z u, Game.QueryBound (A z u) (q z+1)) (src : Exact X S)

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

include lim src

theorem remainder_iff :
    UniformSmall (magnitude (remainder J hh K e S f A C X pw t)) ↔
      Balanced (poll J hh K e f A C X pw t) := by
  have eq := remainder_eq (J := J) (hh := hh) (K := K) (e := e) (f := f) C pw t lim src
  rw [funext fun z ↦ funext (eq z)]
  exact balanced_iff _ (card_pos J (width_pos bits q pw) bits t)

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Tally
