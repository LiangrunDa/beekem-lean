module

public import Proofs.BeeKEM.Security.PhaseLearningPruneFilteredRegistered

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.Selective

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

variable (J : Cuts q N) (hh : ∀ z, 0 < h z)
    (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z)) (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q) (U : Attention P m q h N)

def Observed : Prop :=
  ∀ z k, OriginalReads (fun x ↦ A z (Derived.tags x)) (J z) (U z k)

omit [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins] in
theorem Observed.listens (ok : Observed J A U) : Listens J A U :=
  fun z k ↦ OriginalReads.stage _ _ _ k (ok z k)

omit [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins] in
theorem observed_all : Observed J A (h := h) (fun z _ _ _ ↦ Common.all (m z)) :=
  fun _ _ ↦ OriginalReads.all _ _

def Covered : Prop :=
  ∀ z k, 1 ≤ k → ∀ i, ∀ᵐ x ∂draws (S z) (m z) (q z) (h z),
    Registered (generate (m z) (q z) (h z) (hh z) (K z) (e z)) (f z)
      (fun x ↦ A z (Derived.tags x)) (J z) (U z k) k i x

theorem Covered.of_protected
    (ok : ∀ z k, 1 ≤ k → ∀ i, ∀ᵐ x ∂draws (S z) (m z) (q z) (h z),
      Protected (generate (m z) (q z) (h z) (hh z) (K z) (e z)) (f z)
        (A z (Derived.tags x)) (q z) k (U z k i x) x) : Covered J hh K e S f A U :=
  fun z k pos i ↦ (ok z k pos i).mono fun x hx ↦ Registered.of_protected _ _ _ _ _ _ i x hx

theorem Covered.zero (ok : Covered J hh K e S f A U) (z k : Nat) (pos : 1 ≤ k) (b : Bool) :
    charges J hh K e S f A U b z k = 0 := by
  let D := generate (m z) (q z) (h z) (hh z) (K z) (e z)
  have zero (i) := value_zero D (f z) (fun x ↦ A z (Derived.tags x)) (J z) (U z k) k
    (draws (S z) (m z) (q z) (h z)) i (ok z k pos i) b
  unfold charges
  simp only [D] at zero
  simp only [zero,mean_const (J z).positive]

theorem Covered.rare (ok : Covered J hh K e S f A U) : Rare J hh K e S f A U := by
  intro b
  refine ⟨_,Negligible.zero,fun z k hk ↦ ?_⟩
  dsimp only
  rw [Covered.zero _ _ _ _ _ _ _ _ ok z k hk b,ENNReal.ofReal_zero]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem Rare.outside (rare : Rare J hh K e S f A U)
    (short : ∀ z, Tiny (J z)) (reads : Observed J A U) :
    UniformSmall (magnitude (outsideScore J hh K e S f A)) := by
  rw [outsideScore_eq J hh K e S f A U short (Observed.listens _ _ _ reads)]
  exact rare.small

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.Selective
