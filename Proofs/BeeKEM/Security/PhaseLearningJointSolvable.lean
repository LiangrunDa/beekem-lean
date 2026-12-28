module

public import Proofs.BeeKEM.Security.PhaseLearningJointMain

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.Joint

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

open Teach (Plans)
open HeldOut (Trace)
open Wide.Select.Lottery.Retry (mean_const)

def scored {α : Type} {m : Nat} (k : Nat) (a : α → Pair m) : Set (Trace m) :=
  {v | Game.Accept k true v ∧ ∃ x b, a x b = v}

theorem contains_pair {α : Type} {m : Nat} (k : Nat) (a : α → Pair m) (x : α) :
    Eligible k (scored k a) (a x) :=
  fun b win ↦ ⟨win,x,b,rfl⟩

variable (J : Cuts q N) (hh : ∀ z, 0 < h z)
    (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z)) (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q) (C : Plans bits m q N B W)

def outputs (z k : Nat) (d : Seeds bits q N z) :=
  run k (generate (m z) (q z) (h z) (hh z) (K z) (e z)) (f z)
    (fun u ↦ stage (J z) k d (A z u))

def Solvable : Prop :=
  ∀ z k, 1 ≤ k → ∀ d, Feasible (C z k d) k (scored k (outputs J hh K e f A z k d))

variable {J hh K e S f A C}

theorem Solvable.supported (ok : Solvable J hh K e f A C) :
    Supported J hh K e S f A C (Teach.budget m q B W) (fun _ _ ↦ 0) := by
  intro z k hk
  refine ⟨fun _ ↦ (Teach.budget m q B W z : ℝ), fun _ ↦ 0,?_,?_,?_⟩
  · intro d
    refine ⟨_,_,ok z k hk d,small_full _ _ _,le_rfl,?_⟩
    let a := outputs J hh K e f A z k d
    have nil : {ω | ¬ Eligible k (scored k a) (a ω)} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω h ↦ h (contains_pair k a ω)
    exact le_of_eq ((congrArg (Measure.real _) nil).trans measureReal_empty)
  · rw [mean_const ((J z).nonempty (bits z))]
  · rw [mean_const ((J z).nonempty (bits z))]

end Proofs.BeeKEM.Security.Live.Phase.Learning.Joint
