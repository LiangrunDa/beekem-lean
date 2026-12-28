module

public import Proofs.BeeKEM.Security.PhaseLearningPruneFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune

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

def Supported (B : Nat → Nat) (err : Amount) : Prop :=
  ∀ z k, 1 ≤ k → ∃ b : Seeds bits q N z → ℝ,
    (∀ u, ∃ pool : Set (Trace (m z)), Feasible (F z k u) k (B z) pool ∧
      (law (draws (S z) (m z) (q z) (h z)) (uniform (bits z))).real
        {ω | ¬ Joint.Eligible k pool (Joint.outputs J hh K e f A z k u ω)} ≤ b u) ∧
    mean b ≤ err z k

def Full (B : Nat → Nat) : Prop :=
  ∀ z k, 1 ≤ k → ∀ u, Feasible (F z k u) k (B z)
    (Joint.scored k (Joint.outputs J hh K e f A z k u))

def plans (F : Fields bits m q N W) (r d : Nat) :
    Plans bits m q N (Many.groups m q W r d) W :=
  Many.plans (Many.Meter.rules (fun _ ↦ rule) F) r d

variable {J hh K e S f A F} {r : Nat} {err : Amount}

theorem Full.supported (ok : Full J hh K e f A F B) :
    Supported J hh K e S f A F B (fun _ _ ↦ 0) := by
  intro z k hk
  refine ⟨fun _ ↦ 0,?_,?_⟩
  · intro u
    let a := Joint.outputs J hh K e f A z k u
    refine ⟨_,ok z k hk u,?_⟩
    have nil : {ω | ¬Joint.Eligible k (Joint.scored k a) (a ω)} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω miss ↦ miss (Joint.contains_pair k a ω)
    exact le_of_eq ((congrArg (Measure.real _) nil).trans measureReal_empty)
  · rw [mean_const ((J z).nonempty (bits z))]

theorem Supported.attains (ok : Supported J hh K e S f A F (fun _ ↦ r+1) err) (d : Nat) :
    Attains J hh K e S f A (plans F r d) d err := by
  intro z k hk
  obtain ⟨b,each,price⟩ := ok z k hk
  refine ⟨b,fun u ↦ ?_,price⟩
  obtain ⟨pool,task,rare⟩ := each u
  exact ⟨_,task.ready (Many.limit_pos m q W r d z) (Many.enough m q W r d z),rare⟩

theorem supported_of_cover (ok : BatchFit.Supported J hh K e S f A F B err) :
    Supported J hh K e S f A F B err := by
  intro z k hk
  obtain ⟨b,each,price⟩ := ok z k hk
  refine ⟨b,fun u ↦ ?_,price⟩
  obtain ⟨pool,_,cover,rare⟩ := each u
  exact ⟨_,of_cover cover,rare⟩

omit [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

theorem full_of_cover
    (ok : ∀ z k, 1 ≤ k → ∀ u, Cover (F z k u) k (B z)
      (Joint.scored k (Joint.outputs J hh K e f A z k u))) : Full J hh K e f A F B :=
  fun z k hk u ↦ of_cover (ok z k hk u)

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune
