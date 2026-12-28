module

public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredVCDPanelRun

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Panel

open Wide Wide.Select Wide.Select.Common
open HeldOut (Trace)
open Pack (Feature)
open MeasureTheory IdealSecret SingleChallenge
open Batch.Path (Sources)
open Lottery.Retry (mean mean_const)
open Phase.Auto (Cuts)
open Residual (Amount magnitude)
open Oracle.RandomBits (SameTraining)

open Ordinary (Pairs Flags observation runs)
open Lottery.AddressSampler (finite)
open Pack.Keyed (Policy)
open Pack (Online)
open ByKey (Audit)

open Lottery.AddressSampler (finite_preserving)
open Learning.Meter.Generator (finite_array)

section General

variable {Ω α : Type} [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n w Q : Nat}
    {X : Fin w → Ω}

theorem product_law (src : MeasurePreserving X (finite (Fin w)) μ)
    (run : Coins Ω (Bits n) → α) (locality : ∀ x y, Before Q x y → run x = run y)
    (t : Nat) (E : Set (Fin t → α)) :
    (Measure.pi (fun _ : Fin t ↦ law μ (uniform n))).real
      ((fun ω i ↦ run (ω i)) ⁻¹' E) =
    (finite (Fin ((w*2^(n*Q))^t))).real ((list (run ∘ sample (Q := Q) X)) ⁻¹' E) := by
  let clip := fun y : Nat → Bits n ↦ fun i : Fin Q ↦ y i.val
  let read := fun a : Ω × (Fin Q → Bits n) ↦ run (a.1,cat a.2 (fun _ _ ↦ false))
  let event := (fun (ω : Fin t → Ω × (Fin Q → Bits n)) i ↦ read (ω i)) ⁻¹' E
  let project := fun (ω : Fin t → Coins Ω (Bits n)) i ↦ Prod.map id clip (ω i)
  have hit : (fun (ω : Fin t → Coins Ω (Bits n)) i ↦ run (ω i)) ⁻¹' E =
      project ⁻¹' event := by
    ext ω
    apply iff_of_eq
    apply congrArg (· ∈ E)
    funext i
    exact locality (ω i) _ ⟨rfl,fun j hj ↦ (cat_before (clip (ω i).2)
      (fun _ _ ↦ false) ⟨j,hj⟩).symm⟩
  let small := μ.prod (block (uniform n) Q)
  have meas : NullMeasurableSet event (Measure.pi fun _ : Fin t ↦ small) :=
    (Set.to_countable event).measurableSet.nullMeasurableSet
  have one := (MeasurePreserving.id μ).prod (head_preserving (uniform n) Q)
  have many := measurePreserving_pi (fun _ : Fin t ↦ law μ (uniform n))
    (fun _ ↦ small) (f := fun _ ↦ Prod.map id clip) (fun _ ↦ one)
  have oneDraw := (src.prod (MeasurePreserving.id (block (uniform n) Q))).comp
    (finite_ticket w n Q)
  have allDraw := measurePreserving_pi (fun _ : Fin t ↦ finite (Fin (w*2^(n*Q))))
    (fun _ ↦ small) (f := fun _ ↦ Prod.map X id ∘ ticket n w Q) (fun _ ↦ oneDraw)
  have split := finite_preserving
    (finFunctionFinEquiv.symm : Fin ((w*2^(n*Q))^t) ≃ (Fin t → Fin (w*2^(n*Q))))
  rw [finite_array] at split
  rw [hit]
  exact (many.measureReal_preimage meas).trans
    ((allDraw.comp split).measureReal_preimage meas).symm

end General

variable {P : Suite} {m q h n w : Nat}
    [MeasurableSpace P.PK] [MeasurableSpace P.SK] [MeasurableSpace P.DK]
    [MeasurableSpace P.Coins]
    (G : Data (User m) (Draw P m q h) P n)
    (S : Sources P Unit) (f : Transform (Draw P m q h) n)
    (A : Derived.Tagged P n m q) (k B t : Nat)

noncomputable def probability : ℝ :=
  (Measure.pi fun _ : Fin t ↦ law (Wide.draws S m q h) (uniform n)).real
    {ω | pass q k B (fun i ↦ Joint.run k G f A (ω i) false) = false}

variable [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]
    {X : Fin w → Draw P m q h}

theorem exact_rate (source : MeasurePreserving X (finite (Fin w)) (Wide.draws S m q h))
    (lim : ∀ a, Game.QueryBound (A a) (q+1)) :
    probability G S f A k B t =
      Tally.portion (fun s : Fin ((w*2^(n*(q+1)))^t) ↦
        !(Meter.verify q k B (list (fun u ↦ Joint.run k G f A (sample X u) false) s)).value) := by
  let E := {Y : Fin t → Joint.Pair m | pass q k B (fun i ↦ Y i false) = false}
  refine (product_law source (Joint.run k G f A) (Joint.joint_prefix k G f A lim) t E).trans ?_
  rw [Training.portion]
  apply congrArg (Measure.real _)
  ext s
  simp only [Set.mem_preimage,E,Set.mem_ofPred_eq,Bool.not_eq_true',Meter.verify_value]
  rfl

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Panel
