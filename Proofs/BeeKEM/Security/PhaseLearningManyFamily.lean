module

public import Proofs.BeeKEM.Security.PhaseCostManyRule

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Many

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

def plans (R : Rules bits m q N W) (r d : Nat) :
    Plans bits m q N (groups m q W r d) W :=
  fun z k a ↦ plan (R z k a) r (limit m q W r d z) (limit_pos m q W r d z)

variable (J : Cuts q N) (hh : ∀ z, 0 < h z)
    (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z)) (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q) (R : Rules bits m q N W)

def Supported (r : Nat) (err : Amount) : Prop :=
  ∀ z k, 1 ≤ k → ∃ b : Seeds bits q N z → ℝ,
    (∀ u, ∃ pool : Set (Trace (m z)), On (R z k u) k r pool ∧
      (law (draws (S z) (m z) (q z) (h z)) (uniform (bits z))).real
        {ω | ¬ Joint.Eligible k pool (Joint.outputs J hh K e f A z k u ω)} ≤ b u) ∧
    mean b ≤ err z k

def Solved (r : Nat) : Prop :=
  ∀ z k, 1 ≤ k → ∀ u, On (R z k u) k r (Joint.scored k (Joint.outputs J hh K e f A z k u))

variable {J hh K e S f A R} {r : Nat} {err : Amount}

theorem Solved.supported (ok : Solved J hh K e f A R r) :
    Supported J hh K e S f A R r (fun _ _ ↦ 0) := by
  intro z k hk
  refine ⟨fun _ ↦ 0,?_,?_⟩
  · intro u
    let a := Joint.outputs J hh K e f A z k u
    refine ⟨_,ok z k hk u,?_⟩
    have nil : {ω | ¬Joint.Eligible k (Joint.scored k a) (a ω)} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω miss ↦ miss (Joint.contains_pair k a ω)
    exact le_of_eq ((congrArg (Measure.real _) nil).trans measureReal_empty)
  · rw [mean_const ((J z).nonempty (bits z))]

theorem Supported.attains (ok : Supported J hh K e S f A R r err) (d : Nat) :
    Diagonal.Attains J hh K e S f A (plans R r d) d err := by
  intro z k hk
  obtain ⟨b,each,price⟩ := ok z k hk
  refine ⟨b,fun u ↦ ?_,price⟩
  obtain ⟨pool,task,rare⟩ := each u
  exact ⟨_,task.works (limit_pos m q W r d z) (enough m q W r d z),rare⟩

theorem supported_pairs {F : Fields bits m q N W}
    (ok : BatchFit.Supported J hh K e S f A F (fun _ ↦ r+1) err) :
    Supported J hh K e S f A (Meter.rules (fun _ ↦ pairs) F) r err := by
  intro z k hk
  obtain ⟨b,each,price⟩ := ok z k hk
  refine ⟨b,fun u ↦ ?_,price⟩
  obtain ⟨pool,h,cover,rare⟩ := each u
  exact ⟨_,pairs_on h cover,rare⟩

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Many
