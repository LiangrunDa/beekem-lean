module

public import Proofs.BeeKEM.Security.PhaseLearningColorPolarMethods

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Polar

open Wide Wide.Select Wide.Select.Common
open HeldOut (Trace)
open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Wide.Select.Common.Route.Adaptive.Prefix
open Wide.Select.Lottery.Retry (mean mean_const)
open Phase.Auto (Cuts)
open Residual (Amount)

variable {P : Nat → Suite} {bits m q h N W : Nat → Nat}
    {hh : ∀ z, 0 < h z} {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {J : Cuts q N} {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}
    {A : Derived.Actors P bits m q} {F : Fields bits m q N W} {C : Method}

def Checked (J : Cuts q N) (hh : ∀ z, 0 < h z)
    (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q) (F : Fields bits m q N W) (C : Method) : Prop :=
  ∀ z k, 1 ≤ k → ∀ u, C.accepts z (F z k u) k
    (Joint.scored k (Joint.outputs J hh K e f A z k u))

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    {S : ∀ z, Sources (P z) Unit} {err : Amount}

def Tolerates (J : Cuts q N) (hh : ∀ z, 0 < h z)
    (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z)) (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q) (F : Fields bits m q N W) (C : Method) (err : Amount) : Prop :=
  ∀ z k, 1 ≤ k → ∃ b : Seeds bits q N z → ℝ,
    (∀ u, ∃ pool : Set (Trace (m z)), C.accepts z (F z k u) k pool ∧
      (law (draws (S z) (m z) (q z) (h z)) (uniform (bits z))).real
        {ω | ¬ Joint.Eligible k pool (Joint.outputs J hh K e f A z k u ω)} ≤ b u) ∧
    mean b ≤ err z k

theorem Checked.tolerates (ok : Checked J hh K e f A F C) :
    Tolerates J hh K e S f A F C (fun _ _ ↦ 0) := by
  intro z k hk
  refine ⟨fun _ ↦ 0,?_,?_⟩
  · intro u
    let a := Joint.outputs J hh K e f A z k u
    refine ⟨_,ok z k hk u,?_⟩
    have nil : {ω | ¬Joint.Eligible k (Joint.scored k a) (a ω)} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω miss ↦ miss (Joint.contains_pair k a ω)
    exact le_of_eq ((congrArg (Measure.real _) nil).trans measureReal_empty)
  rw [mean_const ((J z).nonempty (bits z))]

theorem Tolerates.attains (ok : Tolerates J hh K e S f A F C err) (d : Nat) :
    Attains J hh K e S f A (C.run F d) d err := by
  intro z k hk
  obtain ⟨b,each,price⟩ := ok z k hk
  refine ⟨b,fun u ↦ ?_,price⟩
  obtain ⟨pool,task,rare⟩ := each u
  exact ⟨_,C.ready task d,rare⟩

theorem Checked.attains (ok : Checked J hh K e f A F C) (d : Nat) :
    Attains J hh K e S f A (C.run F d) d (fun _ _ ↦ 0) :=
  ok.tolerates.attains d

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Polar
