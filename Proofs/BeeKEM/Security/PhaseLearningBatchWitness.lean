module

public import Proofs.BeeKEM.Security.PhaseCostTwoPlans
public import Proofs.BeeKEM.Security.PhaseLearningBatchDiagonal

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit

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

open HeldOut (Trace)
open Wide.Select.Lottery.Retry (mean_const)

variable (J : Cuts q N) (hh : ∀ z, 0 < h z)
    (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z)) (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q) (F : Fields bits m q N W)

def witness (B : Nat → Nat) (z k : Nat) (u : Seeds bits q N z) (b : ℝ) : Prop :=
  ∃ pool : Set (Trace (m z)),
    Helly (F z k u) k pool ∧ Cover (F z k u) k (B z) pool ∧
    (law (draws (S z) (m z) (q z) (h z)) (uniform (bits z))).real
      {ω | ¬Joint.Eligible k pool (Joint.outputs J hh K e f A z k u ω)} ≤ b

def Supported (B : Nat → Nat) (err : Amount) : Prop :=
  ∀ z k, 1 ≤ k → ∃ b : Seeds bits q N z → ℝ,
    (∀ u, witness J hh K e S f A F B z k u (b u)) ∧ mean b ≤ err z k

def ExactCover (B : Nat → Nat) : Prop :=
  ∀ z k, 1 ≤ k → ∀ u,
    let pool := Joint.scored k (Joint.outputs J hh K e f A z k u)
    Helly (F z k u) k pool ∧ Cover (F z k u) k (B z) pool

variable {J hh K e S f A F} {err : Amount}

theorem ExactCover.supported (ok : ExactCover J hh K e f A F B) :
    Supported J hh K e S f A F B (fun _ _ ↦ 0) := by
  intro z k hk
  refine ⟨fun _ ↦ 0,?_,?_⟩
  · intro u
    let a := Joint.outputs J hh K e f A z k u
    obtain ⟨h,cover⟩ := ok z k hk u
    refine ⟨_,h,cover,?_⟩
    have nil : {ω | ¬Joint.Eligible k (Joint.scored k a) (a ω)} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω miss ↦ miss (Joint.contains_pair k a ω)
    exact le_of_eq ((congrArg (Measure.real _) nil).trans measureReal_empty)
  · rw [mean_const ((J z).nonempty (bits z))]

theorem Supported.two (ok : Supported J hh K e S f A F (fun _ ↦ 2) err) :
    Teachable J hh K e S f A (Two.plans F) err := by
  intro z k hk
  obtain ⟨b,each,price⟩ := ok z k hk
  refine ⟨b,fun u ↦ ?_,price⟩
  obtain ⟨pool,h,cover,le⟩ := each u
  exact ⟨pool,Two.trains h cover,le⟩

omit [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

theorem ExactCover.two (ok : ExactCover J hh K e f A F (fun _ ↦ 2)) :
    Solved J hh K e f A (Two.plans F) :=
  fun z k hk u ↦ Two.trains (ok z k hk u).1 (ok z k hk u).2

theorem Two.solved_iff
    (h : ∀ z k, 1 ≤ k → ∀ u, Helly (F z k u) k
      (Joint.scored k (Joint.outputs J hh K e f A z k u))) :
    Solved J hh K e f A (plans F) ↔ ExactCover J hh K e f A F (fun _ ↦ 2) :=
  ⟨fun ok z k hk u ↦ ⟨h z k hk u,(ok z k hk u).cover fun _ hx ↦ hx.1⟩, ExactCover.two⟩

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit
