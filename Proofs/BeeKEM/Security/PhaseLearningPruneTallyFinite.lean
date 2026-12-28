module

public import Proofs.BeeKEM.Security.PhaseLearningPruneTallyCap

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

variable {U : Nat → Type*} [∀ z, Fintype (U z)]

def FiniteBalance (q : Nat → Nat) (p : ∀ z, Nat → Bool → U z → Bool) : Prop :=
  ∀ d : Nat, ∃ l : Nat, ∀ z ≥ l, ∀ k : Nat, 1 ≤ k → k ≤ q z + 2 →
    z^d * distance (p z k) ≤ Fintype.card (U z)

theorem finite_iff {p : ∀ z, Nat → Bool → U z → Bool}
    (same : ∀ z k, p z k = p z (cap (q z+1) k)) :
    Balanced p ↔ FiniteBalance q p := by
  constructor
  · intro good d
    obtain ⟨l,le⟩ := good d
    exact ⟨l,fun z hz k hk _ ↦ le z hz k hk⟩
  intro good d
  obtain ⟨l,le⟩ := good d
  refine ⟨l,fun z hz k hk ↦ ?_⟩
  rw [same z k]
  exact le z hz _ (cap_pos _ hk) (cap_le _ _)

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

theorem finite_remainder_iff (stable : Oracle.RandomBits.SameTraining C J P h) :
    UniformSmall (magnitude (remainder J hh K e S f A C X pw t)) ↔
      FiniteBalance q (poll J hh K e f A C X pw t) :=
  (remainder_iff C pw t lim src).trans (finite_iff (poll_cap J hh K e f X pw t lim stable))

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Tally
